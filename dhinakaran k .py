IMPLEMENTATION AND CODE

#!/usr/bin/env python3
# python chess_game.py

import sys
import os
import pygame
import threading
import time
import copy
from collections import defaultdict, deque

FPS = 30
SQUARE_SIZE = 80
BOARD_MARGIN = 40
SIDE_PANEL = 300
WIDTH = SQUARE_SIZE * 8 + BOARD_MARGIN * 2 + SIDE_PANEL
HEIGHT = SQUARE_SIZE * 8 + BOARD_MARGIN * 2
WHITE = (245, 245, 245)
BLACK = (20, 20, 20)
LIGHT_BROWN = (240, 217, 181)
DARK_BROWN = (181, 136, 99)
HIGHLIGHT_COLOR = (0, 255, 0, 120)
LAST_MOVE_COLOR = (246, 246, 105, 160)
SELECT_COLOR = (50, 200, 255, 160)
LEGAL_MOVE_COLOR = (100, 255, 100, 160)
CAPTURE_COLOR = (255, 100, 100, 160)
FONT_NAME = None
DEFAULT_AI_DEPTH = 3

IMAGE_NAMES = {
    'P': 'wP.png', 'p': 'bP.png',
    'N': 'wN.png', 'n': 'bN.png',
    'B': 'wB.png', 'b': 'bB.png',
    'R': 'wR.png', 'r': 'bR.png',
    'Q': 'wQ.png', 'q': 'bQ.png',
    'K': 'wK.png', 'k': 'bK.png',
}

def load_images_or_exit(size):
    images = {}
    for key, fname in IMAGE_NAMES.items():
        if not os.path.exists(fname):
            print(f"Missing image file: {fname}\nPlace it in the same folder as this script.")
            pygame.quit()
            sys.exit(1)
        img = pygame.image.load(fname).convert_alpha()
        images[key] = pygame.transform.smoothscale(img, (size, size))
    return images

class Move:
    def __init__(self, start_sq, end_sq, piece_moved, piece_captured='.', is_enpassant=False,
                 is_castle=False, promotion=None, prev_castling_rights=None, prev_enpassant=None):
        self.start_row, self.start_col = start_sq
        self.end_row, self.end_col = end_sq
        self.piece_moved = piece_moved
        self.piece_captured = piece_captured
        self.is_pawn_promotion = promotion is not None
        self.promotion = promotion
        self.is_enpassant = is_enpassant
        self.is_castle = is_castle
        self.prev_castling_rights = prev_castling_rights
        self.prev_enpassant = prev_enpassant

    def get_chess_notation(self):
        cols_to_files = 'abcdefgh'
        rows_to_ranks = '87654321'
        s = cols_to_files[self.start_col] + rows_to_ranks[self.start_row]
        e = cols_to_files[self.end_col] + rows_to_ranks[self.end_row]
        promo = ''
        if self.promotion:
            promo = '=' + self.promotion.upper()
        return s + e + promo

class GameState:
    def __init__(self):
        self.reset()

    def reset(self):
        self.board = [
            ['r', 'n', 'b', 'q', 'k', 'b', 'n', 'r'],
            ['p'] * 8,
            ['.'] * 8,
            ['.'] * 8,
            ['.'] * 8,
            ['.'] * 8,
            ['P'] * 8,
            ['R', 'N', 'B', 'Q', 'K', 'B', 'N', 'R'],
        ]
        self.white_to_move = True
        self.castling_rights = [True, True, True, True]
        self.enpassant_target = None 
        self.halfmove_clock = 0
        self.fullmove_number = 1
        self.move_log = []
        self.position_history = defaultdict(int)
        self.update_position_history()
        self.white_king_location = (7, 4)
        self.black_king_location = (0, 4)
        self.captured_white = []
        self.captured_black = []

    def update_position_history(self):
        key = self.fen_board_key()
        self.position_history[key] += 1

    def fen_board_key(self):
        rows = []
        for r in self.board:
            rows.append(''.join(r))
        board_str = '/'.join(rows)
        side = 'w' if self.white_to_move else 'b'
        castle = ''.join(['K' if self.castling_rights[0] else '',
                          'Q' if self.castling_rights[1] else '',
                          'k' if self.castling_rights[2] else '',
                          'q' if self.castling_rights[3] else ''])
        if not castle: castle = '-'
        enp = '-'
        if self.enpassant_target:
            cols_to_files = 'abcdefgh'
            rows_to_ranks = '87654321'
            enp = cols_to_files[self.enpassant_target[1]] + rows_to_ranks[self.enpassant_target[0]]
        return f"{board_str} {side} {castle} {enp}"

    def make_move(self, move):
        sr, sc = move.start_row, move.start_col
        er, ec = move.end_row, move.end_col
        moving = move.piece_moved
        captured = self.board[er][ec]
        move.prev_castling_rights = self.castling_rights.copy()
        move.prev_enpassant = self.enpassant_target
        if moving.isupper():
            if captured != '.':
                self.captured_white.append(captured)
        else:
            if captured != '.':
                self.captured_black.append(captured)
        if moving.upper() == 'P' or captured != '.':
            self.halfmove_clock = 0
        else:
            self.halfmove_clock += 1

        self.board[er][ec] = moving
        self.board[sr][sc] = '.'
        if moving == 'K':
            self.white_king_location = (er, ec)
            if abs(ec - sc) == 2:
                move.is_castle = True
                if ec == 6:
                    self.board[er][5] = self.board[er][7]
                    self.board[er][7] = '.'
                else:  # queenside
                    self.board[er][3] = self.board[er][0]
                    self.board[er][0] = '.'
        elif moving == 'k':
            self.black_king_location = (er, ec)
            if abs(ec - sc) == 2:
                move.is_castle = True
                if ec == 6:
                    self.board[er][5] = self.board[er][7]
                    self.board[er][7] = '.'
                else:
                    self.board[er][3] = self.board[er][0]
                    self.board[er][0] = '.'
        if move.is_enpassant:
            if moving == 'P':
                cap_r = er + 1
                cap_c = ec
                captured = self.board[cap_r][cap_c]
                self.board[cap_r][cap_c] = '.'
                self.captured_white.append(captured) if captured != '.' else None
            else:
                cap_r = er - 1
                cap_c = ec
                captured = self.board[cap_r][cap_c]
                self.board[cap_r][cap_c] = '.'
                self.captured_black.append(captured) if captured != '.' else None
        if moving.upper() == 'P' and abs(er - sr) == 2:
            self.enpassant_target = ((sr + er) // 2, sc)
        else:
            self.enpassant_target = None

        if move.is_pawn_promotion:
            piece = move.promotion if move.promotion else ('Q' if moving.isupper() else 'q')
            self.board[er][ec] = piece
        self.update_castling_rights_after_move(sr, sc, er, ec, moving, captured)
        self.white_to_move = not self.white_to_move
        if not self.white_to_move:
            self.fullmove_number += 1

        self.move_log.append(move)
        self.update_position_history()

    def update_castling_rights_after_move(self, sr, sc, er, ec, moving, captured):
        if moving == 'K':
            self.castling_rights[0] = False
            self.castling_rights[1] = False
        if moving == 'k':
            self.castling_rights[2] = False
            self.castling_rights[3] = False
        if (sr, sc) == (7, 0) or (er, ec) == (7, 0) or captured == 'R' and (er, ec) == (7, 0):
            self.castling_rights[1] = False
        if (sr, sc) == (7, 7) or (er, ec) == (7, 7) or captured == 'R' and (er, ec) == (7, 7):
            self.castling_rights[0] = False
        if (sr, sc) == (0, 0) or (er, ec) == (0, 0) or captured == 'r' and (er, ec) == (0, 0):
            self.castling_rights[3] = False
        if (sr, sc) == (0, 7) or (er, ec) == (0, 7) or captured == 'r' and (er, ec) == (0, 7):
            self.castling_rights[2] = False

    def undo_move(self):
        if not self.move_log:
            return
        move = self.move_log.pop()
        sr, sc = move.start_row, move.start_col
        er, ec = move.end_row, move.end_col
        self.board[sr][sc] = move.piece_moved
        if move.is_pawn_promotion:
            self.board[er][ec] = 'P' if move.piece_moved.isupper() else 'p'
        else:
            self.board[er][ec] = move.piece_captured if move.piece_captured else '.'
        if move.is_enpassant:
            if move.piece_moved == 'P':
                self.board[er+1][ec] = 'p'
                self.board[er][ec] = '.'
                if self.captured_black: self.captured_black.pop()
            else:
                self.board[er-1][ec] = 'P'
                self.board[er][ec] = '.'
                if self.captured_white: self.captured_white.pop()
        if move.is_castle:
            if move.piece_moved == 'K':
                if ec == 6:
                    self.board[er][7] = self.board[er][5]
                    self.board[er][5] = '.'
                else:
                    self.board[er][0] = self.board[er][3]
                    self.board[er][3] = '.'
            else:
                if ec == 6:
                    self.board[er][7] = self.board[er][5]
                    self.board[er][5] = '.'
                else:
                    self.board[er][0] = self.board[er][3]
                    self.board[er][3] = '.'
        if move.piece_moved == 'K':
            self.white_king_location = (sr, sc)
        elif move.piece_moved == 'k':
            self.black_king_location = (sr, sc)
        self.castling_rights = move.prev_castling_rights if move.prev_castling_rights is not None else self.castling_rights
        self.enpassant_target = move.prev_enpassant
        self.white_to_move = not self.white_to_move
        if self.white_to_move:
            self.fullmove_number -= 1
        key = self.fen_board_key()
        if self.position_history.get(key, 0) > 0:
            self.position_history[key] -= 1
    def in_bounds(self, r, c):
        return 0 <= r < 8 and 0 <= c < 8

    def get_valid_moves(self):
        moves = self.get_all_possible_moves()
        legal_moves = []
        for m in moves:
            snapshot = copy.deepcopy(self)
            snapshot.make_move(m)
            if not snapshot.is_in_check(not snapshot.white_to_move):
                legal_moves.append(m)
        return legal_moves

    def is_in_check(self, white):
        king_loc = self.white_king_location if white else self.black_king_location
        return self.square_under_attack(king_loc[0], king_loc[1], not white)

    def square_under_attack(self, r, c, by_white):
        directions = [(-1,0),(1,0),(0,-1),(0,1),(-1,-1),(-1,1),(1,-1),(1,1)]
        enemy_pawns = 'P' if by_white else 'p'
        enemy_knight = 'N' if by_white else 'n'
        enemy_bishop = 'B' if by_white else 'b'
        enemy_rook = 'R' if by_white else 'r'
        enemy_queen = 'Q' if by_white else 'q'
        enemy_king = 'K' if by_white else 'k'

        if by_white:
            for dc in (-1, 1):
                rr, cc = r+1, c+dc
                if self.in_bounds(rr, cc) and self.board[rr][cc] == 'P':
                    return True
        else:
            for dc in (-1, 1):
                rr, cc = r-1, c+dc
                if self.in_bounds(rr, cc) and self.board[rr][cc] == 'p':
                    return True
        knight_moves = [(-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)]
        for dr, dc in knight_moves:
            rr, cc = r + dr, c + dc
            if self.in_bounds(rr, cc) and self.board[rr][cc] == enemy_knight:
                return True

        for dr, dc in directions:
            rr, cc = r + dr, c + dc
            steps = 1
            while self.in_bounds(rr, cc):
                piece = self.board[rr][cc]
                if piece != '.':
                    if piece == enemy_king and steps == 1:
                        return True
                    if dr == 0 or dc == 0:
                        if piece == enemy_rook or piece == enemy_queen:
                            return True
                    if dr != 0 and dc != 0:
                        if piece == enemy_bishop or piece == enemy_queen:
                            return True
                    break
                rr += dr
                cc += dc
                steps += 1
        return False

    def get_all_possible_moves(self):
        moves = []
        for r in range(8):
            for c in range(8):
                piece = self.board[r][c]
                if piece == '.':
                    continue
                white_piece = piece.isupper()
                if white_piece != self.white_to_move:
                    continue
                if piece.upper() == 'P':
                    self.get_pawn_moves(r, c, moves)
                elif piece.upper() == 'N':
                    self.get_knight_moves(r, c, moves)
                elif piece.upper() == 'B':
                    self.get_bishop_moves(r, c, moves)
                elif piece.upper() == 'R':
                    self.get_rook_moves(r, c, moves)
                elif piece.upper() == 'Q':
                    self.get_queen_moves(r, c, moves)
                elif piece.upper() == 'K':
                    self.get_king_moves(r, c, moves)
        return moves
    def get_pawn_moves(self, r, c, moves):
        piece = self.board[r][c]
        dir = -1 if piece.isupper() else 1
        start_row = 6 if piece.isupper() else 1
        enemy = lambda p: p != '.' and p.isupper() != piece.isupper()

        if self.in_bounds(r + dir, c) and self.board[r + dir][c] == '.':
            if (r + dir == 0 and piece.isupper()) or (r + dir == 7 and piece.islower()):
                for promo in ['Q', 'R', 'B', 'N']:
                    promotion = promo if piece.isupper() else promo.lower()
                    moves.append(Move((r, c), (r + dir, c), piece, '.', promotion=promotion))
            else:
                moves.append(Move((r, c), (r + dir, c), piece, '.'))
            if r == start_row and self.board[r + 2 * dir][c] == '.':
                moves.append(Move((r, c), (r + 2 * dir, c), piece, '.'))
        for dc in (-1, 1):
            nc = c + dc
            nr = r + dir
            if self.in_bounds(nr, nc):
                target = self.board[nr][nc]
                if enemy(target):
                    if (nr == 0 and piece.isupper()) or (nr == 7 and piece.islower()):
                        for promo in ['Q', 'R', 'B', 'N']:
                            promotion = promo if piece.isupper() else promo.lower()
                            moves.append(Move((r, c), (nr, nc), piece, target, promotion=promotion))
                    else:
                        moves.append(Move((r, c), (nr, nc), piece, target))
        if self.enpassant_target:
            ep_r, ep_c = self.enpassant_target
            if ep_r == r + dir and abs(ep_c - c) == 1:
                moves.append(Move((r, c), (ep_r, ep_c), piece, 'p' if piece.isupper() else 'P', is_enpassant=True))
    def get_knight_moves(self, r, c, moves):
        piece = self.board[r][c]
        ally = lambda p: p != '.' and p.isupper() == piece.isupper()
        knight_moves = [(-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)]
        for dr, dc in knight_moves:
            nr, nc = r + dr, c + dc
            if self.in_bounds(nr, nc):
                target = self.board[nr][nc]
                if not ally(target):
                    moves.append(Move((r, c), (nr, nc), piece, target if target != '.' else '.'))
    def get_bishop_moves(self, r, c, moves):
        self.get_sliding_moves(r, c, [(-1,-1),(-1,1),(1,-1),(1,1)], moves)

    def get_rook_moves(self, r, c, moves):
        self.get_sliding_moves(r, c, [(-1,0),(1,0),(0,-1),(0,1)], moves)

    def get_queen_moves(self, r, c, moves):
        self.get_sliding_moves(r, c, [(-1,0),(1,0),(0,-1),(0,1),(-1,-1),(-1,1),(1,-1),(1,1)], moves)

    def get_sliding_moves(self, r, c, directions, moves):
        piece = self.board[r][c]
        ally = lambda p: p != '.' and p.isupper() == piece.isupper()
        for dr, dc in directions:
            nr, nc = r + dr, c + dc
            while self.in_bounds(nr, nc):
                target = self.board[nr][nc]
                if target == '.':
                    moves.append(Move((r, c), (nr, nc), piece, '.'))
                else:
                    if not ally(target):
                        moves.append(Move((r, c), (nr, nc), piece, target))
                    break
                nr += dr
                nc += dc
    def get_king_moves(self, r, c, moves):
        piece = self.board[r][c]
        ally = lambda p: p != '.' and p.isupper() == piece.isupper()
        for dr in (-1, 0, 1):
            for dc in (-1, 0, 1):
                if dr == 0 and dc == 0:
                    continue
                nr, nc = r + dr, c + dc
                if self.in_bounds(nr, nc):
                    target = self.board[nr][nc]
                    if not ally(target):
                        moves.append(Move((r, c), (nr, nc), piece, target if target != '.' else '.'))
        if piece == 'K' and self.white_to_move:
            if self.castling_rights[0]:
                if self.board[7][5] == '.' and self.board[7][6] == '.':
                    if not self.square_under_attack(7,4,False) and not self.square_under_attack(7,5,False) and not self.square_under_attack(7,6,False):
                        moves.append(Move((7,4),(7,6), 'K', '.'))
            if self.castling_rights[1]:
                if self.board[7][1] == '.' and self.board[7][2] == '.' and self.board[7][3] == '.':
                    if not self.square_under_attack(7,4,False) and not self.square_under_attack(7,3,False) and not self.square_under_attack(7,2,False):
                        moves.append(Move((7,4),(7,2), 'K', '.'))
        if piece == 'k' and not self.white_to_move:
            if self.castling_rights[2]:
                if self.board[0][5] == '.' and self.board[0][6] == '.':
                    if not self.square_under_attack(0,4,True) and not self.square_under_attack(0,5,True) and not self.square_under_attack(0,6,True):
                        moves.append(Move((0,4),(0,6), 'k', '.'))
            if self.castling_rights[3]:
                if self.board[0][1] == '.' and self.board[0][2] == '.' and self.board[0][3] == '.':
                    if not self.square_under_attack(0,4,True) and not self.square_under_attack(0,3,True) and not self.square_under_attack(0,2,True):
                        moves.append(Move((0,4),(0,2), 'k', '.'))
    def is_checkmate(self):
        return self.is_in_check(self.white_to_move) and len(self.get_valid_moves()) == 0

    def is_stalemate(self):
        return not self.is_in_check(self.white_to_move) and len(self.get_valid_moves()) == 0

    def is_insufficient_material(self):
        pieces = []
        for r in self.board:
            for p in r:
                if p != '.':
                    pieces.append(p)
        others = [p for p in pieces if p.upper() != 'K']
        if not others:
            return True
        if len(others) == 1 and (others[0].upper() in ('B','N')):
            return True
        return False
    def show_board_ascii(self):
        print('\n'.join(' '.join(r) for r in self.board))
PIECE_WEIGHTS = {'P': 100, 'N': 320, 'B': 330, 'R': 500, 'Q': 900, 'K': 20000}
PST = {
    'P': [
         0,  0,  0,  0,  0,  0,  0,  0,
         5, 10, 10,-20,-20, 10, 10,  5,
         5, -5,-10,  0,  0,-10, -5,  5,
         0,  0,  0, 20, 20,  0,  0,  0,
         5,  5, 10, 25, 25, 10,  5,  5,
        10, 10, 20, 30, 30, 20, 10, 10,
        50, 50, 50, 50, 50, 50, 50, 50,
         0,  0,  0,  0,  0,  0,  0,  0
    ],
    'N': [-50,-40,-30,-30,-30,-30,-40,-50,
           -40,-20, 
