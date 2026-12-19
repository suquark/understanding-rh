import RH.Geometry.Reflection.Rows.Force
import RH.Prices.Fit.FitSub
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K S : Type} [Field K]

open SquareCopy Unify
variable {F : Filter (Obj K S → ℝ)}
variable (law : Sheet F id) (cap : Bounded F) (st : Settled F id)
include law cap st

def textBit (K : Type) [Field K] (A : Finset S) :=
  (Raw.label K (Subtype.val : A → S) (Fin 2)).obj

lemma valued {I : Type} [Finite I] (g : I → S)
    (X : Type) [Finite X] [Nonempty X] (A : Finset S) (ha : Set.range g = A) :
    ∀ᶠ p in F, p (Raw.label K g X).obj = width p A * bits X := by
  let u := (Raw.label K g (Fin 2)).obj
  let v := (Raw.label K g X).obj
  obtain ⟨C,top⟩ := cap u
  refine (st.eq (f:=.var v) (g:=.mul (bits X) (.var (textBit K A))) ?_).mono
    (fun p e => e.trans (mul_comm _ _))
  intro d hd
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C/d))
  have np : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have far : C < (n:ℝ)*d := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn)
  let m := ⌊n * bits X⌋₊
  have lo : (m:ℝ) ≤ n * bits X :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits X ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have low : (v^n).Res (u^m) := by
    unfold u v
    rw [Raw.label_pow,Raw.label_pow]
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have high : (u^(m+1)).Res (v^n) := by
    unfold u v
    rw [Raw.label_pow,Raw.label_pow]
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  filter_upwards [law.nonneg u,top,label law g A ha,
    law.res low,law.res high,law.pow u m,law.pow u (m+1),law.pow v n]
    with q wn z e l h e₁ e₂ e₃
  rw [e₁,e₃] at l
  rw [e₂,e₃,Nat.cast_succ] at h
  change |id q v - bits X * width q A| ≤ d
  change id q u = width q A at e
  rw [← e,abs_le]
  change id q u ≤ C at z
  constructor <;> apply le_of_mul_le_mul_left _ np <;>
    linarith only [l,h,z,far,mul_le_mul_of_nonneg_right lo wn,mul_le_mul_of_nonneg_right hi wn]

variable [DecidableEq S]

set_option maxHeartbeats 860000 in
lemma submod {A B : Finset S} (h : (A ∩ B).Nonempty) :
    ∀ᶠ p in F, width p (A ∪ B) + width p (A ∩ B) ≤ width p A + width p B := by
  let c := overhead (Fintype.card ↥(A ∩ B) + Fintype.card ↥B + 1) 2
  have cp : 0 < c := overhead_pos (Nat.succ_pos _) (by decide)
  let L := Real.logb 2 (c:ℝ)
  have nnL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast cp)
  obtain ⟨C,top⟩ := cap (textBit K B)
  refine (st.le (f:=plus (.var (textBit K (A ∪ B))) (.var (textBit K (A ∩ B))))
    (g:=plus (.var (textBit K A)) (.var (textBit K B))) ?_).mono (fun p h => by
      simpa [plus,width,textBit] using h)
  intro D pos
  obtain ⟨k,fit⟩ := exists_nat_gt (max 0 (C * L / D))
  have hk : (0:ℝ) < k := (le_max_left _ _).trans_lt fit
  have gap : C * L < k*D := (div_lt_iff₀ pos).mp ((le_max_right _ _).trans_lt fit)
  obtain ⟨I,_,_,count,ret⟩ := packet K h k (by exact_mod_cast hk)
  let J := Fin (k*k) → Fin 2
  have letters (s : Finset S) (X : Type) [Finite X] [Nonempty X] :
      ∀ᶠ p in F, p (letter K s X) = width p s * bits X :=
    valued law cap st _ _ _ (by simp)
  have bitsJ : bits J = (k:ℝ)^2 := by
    simp [J,bits_fun,bits_two,sq]
  have bitsI : bits I ≤ (k:ℝ)^2 + k*L := by
    have p₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have r : (Nat.card I:ℝ) ≤ ((2:ℝ)^(k*k))*((c:ℝ)^k) := by exact_mod_cast count
    have a := Real.log_le_log (by exact_mod_cast (Nat.card_pos (α:=I))) r
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_mul] at a
    unfold bits L Real.logb
    rw [div_le_iff₀ p₂,add_mul,mul_assoc,div_mul_cancel₀ _ p₂.ne']
    exact a.trans_eq (by ring)
  filter_upwards [law.nonneg (textBit K B),top,law.res ret,letters A J,letters B I,
    letters (A ∪ B) J,letters (A ∩ B) J,
    law.mul (show letter K A J ≠ 0 from Raw.label_ne _ _ _)
      (show letter K B I ≠ 0 from Raw.label_ne _ _ _),
    law.mul (show letter K (A ∪ B) J ≠ 0 from Raw.label_ne _ _ _)
      (show letter K (A ∩ B) J ≠ 0 from Raw.label_ne _ _ _)] with p nn b m a u r z t l
  change 0 ≤ width p B at nn
  change width p B ≤ C at b
  simp only [id_eq] at m t l
  rw [l,t,a,u,r,z,bitsJ] at m
  simp [plus]
  change width p (A ∪ B) + width p (A ∩ B) ≤ width p A + width p B + D
  have full := mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right b nnL).trans_lt gap) hk
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  linarith only [m,full,mul_le_mul_of_nonneg_left bitsI nn]

lemma diminish {A B : Finset S} {x : S} (ha : A.Nonempty) (h : A ⊆ B) :
    ∀ᶠ p in F, width p (insert x B) - width p B ≤ width p (insert x A) - width p A := by
  have hs : A ⊆ insert x A ∩ B := Finset.subset_inter (Finset.subset_insert _ _) h
  have hu : (insert x A ∪ B) = insert x B := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr h]
  filter_upwards [submod law cap st (ha.mono hs),mono law hs] with p l r
  rw [hu] at l
  linarith only [l,r]

end FiniteReflection
