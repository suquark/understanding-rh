module
public import RH.Certificates.Tables.RatChecks
import Mathlib.Data.List.MinMax

/-! Scan the nonzero coefficients once. The score is the negative
p-adic valuation. Equal scores keep the earlier index. -/
@[expose] public section
namespace Certified.RationalRead.Entry
variable {n : ℕ} (p : ℕ) (c : Fin n → ℚ)

def scan : Option (Fin n) :=
  ((List.finRange n).filter fun i => decide (c i ≠ 0)).argmax (digits p ∘ c)

theorem found (nz : live c = true) : (scan p c).isSome = true := by
  simp only [live,decide_eq_true_eq] at nz
  obtain ⟨i,hi⟩ := nz
  rw [Option.isSome_iff_ne_none,scan,ne_eq,List.argmax_eq_none]
  intro bad
  have present : i ∈ (List.finRange n).filter (fun a => decide (c a ≠ 0)) :=
    List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩
  rw [bad] at present
  exact List.not_mem_nil present

def chosen (nz : live c = true) := (scan p c).get (found p c nz)

theorem valid (nz : live c = true) : maximum p c (chosen p c nz) = true := by
  have picked : chosen p c nz ∈ ((List.finRange n).filter fun i =>
      decide (c i ≠ 0)).argmax (digits p ∘ c) := (Option.some_get (found p c nz)).symm
  simp only [maximum,decide_eq_true_eq]
  exact ⟨of_decide_eq_true (List.mem_filter.mp (List.argmax_mem picked)).2,
    fun i hi => List.le_of_mem_argmax (f:=digits p ∘ c) (a:=i)
      (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hi⟩) picked⟩

end Certified.RationalRead.Entry
end
