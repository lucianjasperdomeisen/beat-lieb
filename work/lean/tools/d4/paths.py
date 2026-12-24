"""The folders: LEAN contains BeatLieb/, WORK contains the papers with their certificates. In the repository both follow
from the place of this file. The environment variables BL_LEAN and BL_WORK override them."""
import os, sys
sys.dont_write_bytecode = True
H = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(os.path.normpath(os.environ.get('BL_LEAN', os.path.join(H, '..', '..'))), '')
WORK = os.path.join(os.path.normpath(os.environ.get('BL_WORK', os.path.join(H, '..', '..', '..'))), '')
