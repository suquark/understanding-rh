module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Joint.Upper
import Mathlib.Tactic.Linarith

/-! The fixed-price case is the constant family of rates. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Real
open scoped Classical
namespace Certified.Kit.LocalSheet.Quotation
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} {rate : I → I → ℝ}
variable (r : Quotation G v rate)
variable {Y : Type} [Finite Y] {J : Type}

include r in
/-- Projecting one of two identical wires to a matching entry shows
that a wire has nonnegative price. Arbitrarily large alphabets then
remove the fixed error in its quotation. -/
lemma rate_nn (a b : I) : ∀ᶠ _ in G, 0 ≤ rate a b := by
  by_cases nn : 0 ≤ rate a b
  · exact Eventually.of_forall fun _ => nn
  have h := neg_pos.mpr (lt_of_not_ge nn)
  obtain ⟨q,hq⟩ := exists_nat_gt (Real.exp (r.σ / -rate a b))
  have qpos := (Real.exp_pos _).trans hq
  let : NeZero q := ⟨by exact_mod_cast qpos.ne'⟩
  let L := Layout.wire a b (Fin q)
  let T := wire (Fin q) K
  have nt : T ≠ 0 := Dynamic.Quotation.wire_ne K (Fin q)
  have drop := r.via_table (L:=L.prod L) (M:=L) (Layout.atom a Unit)
    (Dynamic.Quotation.tmul_wire_ne (Fin q) nt) nt (fun s => (s.1,(0,0))) (fun _ => 1)
    (fun k _ _ e => ⟨e.1,L.refl k _⟩) (Layout.pure_const ..)
    (by simp) (fun _ => by
      have e (X : Type) (i : X) : wire X K (i,i) = 1 := by
        change (if i = i then (1 : K) else 0) = 1
        simp
      simp only [Fintype.sum_unique,tmul,e,mul_one])
  have bad := (div_lt_iff₀ h).mp ((Real.lt_log_iff_exp_lt qpos).mpr hq)
  filter_upwards [drop,r.product L L nt nt,r.wired a b (Fin q)] with w le add paid
  rw [add] at le
  rw [Nat.card_fin] at paid
  change |r.money L T w - _| ≤ _ at paid
  linarith only [le,bad,(abs_le.mp paid).2]

def dynamic : Dynamic.Quotation G v (fun _ => rate) where
  money := @r.money
  σ := r.σ
  loss := r.loss
  slack_nn := r.slack_nn
  loss_nn := r.loss_nn
  self a := Eventually.of_forall fun _ => r.self a
  comm a b := Eventually.of_forall fun _ => r.comm a b
  nn := r.rate_nn
  comap := r.comap
  product := @r.product
  wired := r.wired
  power := @r.power
  bounded := @r.bounded
  via_table := @r.via_table
  sum_hit := r.sum_hit

theorem upper {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p q z : J → I) (hz : ∀ j, Pose.Between rate (p j) (q j) (z j) t)
    (s : Finset J) (static : ∀ j ∉ s, p j = z j ∧ q j = z j)
    (L : Layout J Y) (T : Y → K) (ne : T ≠ 0) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in G, r.money (L.map z) T w ≤
      (1-t)*r.money (L.map p) T w + t*r.money (L.map q) T w + ε :=
  r.dynamic.upper ht p q z (fun i => Eventually.of_forall fun _ => hz i) s static L T ne pos

end Certified.Kit.LocalSheet.Quotation
end
