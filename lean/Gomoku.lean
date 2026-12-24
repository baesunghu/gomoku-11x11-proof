import Gomoku.Game       -- the rules, and what "Black can force a win" means: the only file that has to be read and believed
import Gomoku.Strategy   -- three ways to say it mean the same
import Gomoku.Symmetry   -- mirrored positions have the same value
import Gomoku.Cells      -- sets of cells as machine words
import Gomoku.Checker    -- the program that checks a list of moves
import Gomoku.Board      -- what its sets of cells have to do with the board
import Gomoku.Sound      -- the program is right
import Gomoku.Won        -- from an accepted list to a statement about the game
