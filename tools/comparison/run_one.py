"""Guard one native process on macOS. The export includes the referenced library proofs."""
import sys
import subprocess
from pathlib import Path

if sys.platform == "darwin":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from lean_guard import monitor, LIMITS, GiB
    limits = dict(LIMITS, footprint=9 * GiB, rss=12 * GiB)
    sys.exit(monitor(sys.argv[2:], lim=limits, name=sys.argv[1]))
sys.exit(subprocess.call(sys.argv[2:]))
