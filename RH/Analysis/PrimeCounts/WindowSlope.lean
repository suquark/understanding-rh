-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Analysis.PrimeCounts.PoissonWindow
noncomputable section
namespace Disk

def left (α T : ℝ) (k : ℕ) (x : ℝ) := cut (α*max (T+x) 0) k
def profile (α T c : ℝ) (k : ℕ) (x : ℝ) := left α T k x - left α T k (x+c)

end Disk
