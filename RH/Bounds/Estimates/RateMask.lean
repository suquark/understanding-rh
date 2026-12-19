module
public import RH.Bounds.Estimates.RateTerms
public import RH.Geometry.Integration.HingeComparison
public import RH.Geometry.Approximation.Offers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Direct calculation of the two profiles that are actually charged. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation
open ExactPrice.Offset
namespace ExactPrice.Temperatures
section
variable (s : Tent)

def base (x : ℝ) := max (s.f x) (s.g x) - s.row x

def capped (x : ℝ) := max (base s x) (s.f x + s.g x - 1/100*x - s.row x)

theorem ordinary_formula (P : Plane) : s.mask.dummyProfile P = base s (P 0) := by
  have hr : s.mask.row () P = s.row (P 0) := Line.pair_apply ..
  rw [Mask.dummyProfile_apply,Fintype.sum_unique,s.mask_headProfile,s.mask_sideProfile,
    s.mask_profile,hr,Tent.W,base]
  linarith only [min_add_max (s.f (P 0)) (s.g (P 0))]

theorem extra_formula (P : Plane) :
    (s.catalyst finalSite).dummyProfile P = capped s (P 0) := by
  let c : Pair := ⟨finalSite,0⟩
  have same : (s.mask.cap c s.mask_neg).sideProfile (some ()) = s.mask.sideProfile () := rfl
  unfold Tent.catalyst
  erw [Mask.dummyProfile_apply,Fintype.sum_option,Fintype.sum_unique,
    Mask.sideProfile_cap_none,same,Mask.profile_cap]
  have hc : c P = (1/100)*P 0 := by
    simp [c,Pair.apply_def,finalSite,real_inner_smul_left]
  change s.mask.headProfile P - min (s.mask.profile P) (c P) +
    (c P - c P + (s.mask.sideProfile () P - s.row.pair P)) = _
  rw [sub_self,zero_add,s.mask_profile,s.mask_headProfile,s.mask_sideProfile,
    Line.pair_apply,hc,Tent.W,capped,base]
  generalize s.f (P 0) = f
  generalize s.g (P 0) = g
  generalize (1:ℝ)/100 * (P 0) = y
  have m := min_add_max f g
  rcases le_total (min f g) y with h|h
  · rw [min_eq_left h,max_eq_left (by linarith only [m,h] :
      f + g - y - s.row (P 0) ≤ max f g - s.row (P 0))]
    linarith only [m]
  rw [min_eq_right h,max_eq_right (by linarith only [m,h] :
    max f g - s.row (P 0) ≤ f + g - y - s.row (P 0))]
  linarith

end

def mask (s : Tent) (extra : Bool) := if extra then s.catalyst finalSite else s.mask

variable {s : Tent} (a : Slopes s) (o : BranchOrder s) (h : Straight s)

include h in
theorem profile (extra : Bool) :
    (mask s extra).dummyProfile = hinges ((terms a o extra).map (pair s.row.b)) := by
  obtain ⟨i⟩ := h.head
  ext P
  rw [pieces_match a o h i extra P]
  obtain ⟨u,v⟩ := values h i (P 0)
  have e : base s (P 0) =
      max (((s.head i).a - s.row.a) * P 0 - 2*s.row.b) 0 := by
    rw [base,u,v,← max_sub_sub_right,sub_self,Line.eval]; ring_nf
  cases extra with
  | false => exact (ordinary_formula s P).trans e
  | true =>
    change (s.catalyst finalSite).dummyProfile P = max _ _
    rw [extra_formula,capped,e,u,v]
    congr 1
    ring

variable {t : ℝ} (ht : 0 < t)

include ht h in
theorem amount (extra : Bool) :
    (mask s extra).dummy t = quoteList t ((terms a o extra).map (pair s.row.b)) := by
  let l := (terms a o extra).map (pair s.row.b)
  have good : ∀ p ∈ l, p.b < 0 := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
    have g : 0 < w.2 := valid _ _ _ _ hw
    exact neg_lt_zero.mpr (mul_pos (by exact_mod_cast g) h.positive)
  have repr := profile a o h extra
  have mem : quoteList t l ∈ offers t (mask s extra).dummyProfile :=
    ⟨[],l,by simp,good,by simp [repr,l],by simp⟩
  have lo : ∀ u ∈ offers t (mask s extra).dummyProfile, quoteList t l ≤ u := by
    rintro _ ⟨x,y,hx,hy,e,rfl⟩
    rw [repr,← hinges_append] at e
    have w := ArcCost.Allowance.monotone ht (A:=l ++ x)
      (fun p hp => (List.mem_append.mp hp).elim (good p) (hx p)) hy e
    rw [quoteList_append] at w
    exact le_sub_iff_add_le.mpr w
  exact le_antisymm (csInf_le ⟨_,lo⟩ mem) (le_csInf ⟨_,mem⟩ lo)

end ExactPrice.Temperatures
end
