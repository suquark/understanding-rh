module
public import RH.Bounds.Pullback.PullLimit

/-! Appending one new reading costs three requests. The restriction
sends row x to the pair consisting of x and the index of its reading.
This avoids building an intermediate copy with every repeated output. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
open Filter Real
variable {X Y : Type}

theorem append_copies (d e : Data X) (a : Array Y) (f : X → Y)
    (ok : a.Copies (table e) f) :
    ((table d).pair a).Copies (table (join d e)) (fun x => (x,f x)) := by
  intro s hn x y eq
  have p := ((table d).pair_like a s _ _).mp eq
  exact table_join d e s hn x y (((table d).pair_like (table e) s _ _).mpr
    ⟨p.1,ok s hn x y p.2⟩)

namespace Single
variable {A B : Type} [DecidableEq A] (d : Data X) (s : Grid) (m : ℕ) (u : X → A)
def attach : List Request :=
  let k := (letters d.labels u).length
  let a := line s k
  let e := view s d.labels u
  [Request.mark (endpoints s) k (digits m k),
   Request.mul (table d).c a.c, ((table d).pair a).request (table (join d e))
    (fun x => (x,index d.labels u x)) d.labels]

theorem bound [Nonempty X] (q : RawCode → ℝ)
    (h : Reads (attach d s m u) q) :
    q (table (join d (view s d.labels u))).c ≤
      q (table d).c + dist 0 (Survey.site s)*log (letters d.labels u).length + 1/((m:ℝ)+1) := by
  let k := (letters d.labels u).length
  let a := line s k
  let e := view s d.labels u
  let : Nonempty (Fin k) := ⟨⟨0,length_pos d.labels u⟩⟩
  have mul := (table d).product_emitted a (table_exact d) (exact_line s k)
  have two := (table d).pair_exact a (table_exact d) (exact_line s k)
  have cert := ((table d).pair a).emitted _ _ d.labels two (table_exact (join d e))
    (append_copies d e a _ (copy s d.labels u))
  have cap := h _ (List.mem_filterMap.mpr ⟨_,List.mem_cons_self,mark_emits s m k⟩)
  have prod := h _ (List.mem_filterMap.mpr ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,mul⟩)
  have cut := h _ (List.mem_filterMap.mpr
    ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)),cert⟩)
  have eq : q ((table d).pair a).c = q (table d).c + q a.c := by
    simpa only [Test.eq_ok,Lin.eval,abs_nonpos_iff,sub_eq_zero] using prod
  rw [Test.holds,Test.le_ok,Test.le_ok] at cap
  simp only [Lin.eval,Lin.eval_log] at cap
  have l := (sub_nonpos.mp cap.2).trans (limit s m k (length_pos d.labels u))
  rw [add_assoc]
  exact (sub_nonpos.mp ((Test.le_ok ..).mp cut)).trans
    (eq.le.trans (add_le_add le_rfl l))

variable [Nonempty X] [Finite X] [Finite B]
variable {K : Subfield ℂ} (w : ℚ ≃+* K) {V : View Plane X}
    (hd : Shows d.cols V) (c : X → B) (same : ∀ x y, u x = u y ↔ c x = c y)

include hd same in
theorem bound_at (p : Obj K Plane → ℝ)
    (h : Reads (attach d s m u) (natPage p ∘ RationalRead.seen w)) :
    Direct.valueAt p (V ⊔ View.copy (Survey.site s) c) ≤
      Direct.valueAt p V + dist 0 (Survey.site s)*log (Nat.card B) + 1/((m:ℝ)+1) := by
  have he : Shows (view s d.labels u).cols (View.copy (Survey.site s) c) := by
    have eq : View.copy (ExactSites.point s) u = View.copy (Survey.site s) c := by
      ext z x y
      rw [View.rel_copy,View.rel_copy,same]
      rfl
    rw [← eq]
    exact one _ _ _
  have joined : Shows (join d (view s d.labels u)).cols (V ⊔ View.copy (Survey.site s) c) :=
    hd.join he
  have t := bound d s m u _ h
  simp only [Function.comp_apply,identity _ w hd,identity _ w joined] at t
  have mono : log (letters d.labels u).length ≤ log (Nat.card B) :=
    log_le_log (by exact_mod_cast length_pos d.labels u) (by exact_mod_cast count d.labels u c same)
  exact t.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left mono dist_nonneg)) le_rfl)

end Single

end ExactPrice.Pullback
end
