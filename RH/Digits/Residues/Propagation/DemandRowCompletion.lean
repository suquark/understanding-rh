module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Readout.Join
public import RH.Digits.Residues.Propagation.UInsert
public import RH.Digits.Residues.Access.FrobeniusBand
import RH.Bounds.PrimePowers.Readout.Read
public import RH.Digits.Residues.Access.PlaceBand
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    {J : Ice G (ZMod q)}

open scoped RealInnerProductSpace Topology
variable {κ : Type} [Nonempty E] [Finite κ]
    {T : View Plane E}

/-- The copy and the implementation use the same row. The error σ pays
for passing from the panel inequality to a numerical bound on that row. -/
theorem onAxis
    {X : Batch q E} (hX : X.Finite) {C : Ω → ℝ} (pay : bound J T X C)
    (x : E → κ → ZMod q) (v : Plane)
    (g : PL) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ i, (paperDepth T X).Has ((paperDepth T X).ι (fun e => x e i)) g)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ P, 0 ≤ ρ P)
    (bound : ∀ P, ‖P‖ = 1 → ρ P ≤ 1)
    (A : ℝ) (hA : 0 < A)
    (lev : ∀ P, ρ P = max (⟪v,P⟫ / A) 0)
    (hAv : ∀ P, ⟪v, P⟫ ≤ A * ρ P) {e : ℝ} (he : 0 < e)
    {b : ℝ} (budget : ArcCost.Allowance ((ρ ⁻¹' Set.Icc 1 (q:ℝ)).indicator
      (fun P => max (⟪v, P⟫ - g P) 0)) b)
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ y in G, J.center (T ⊔ View.copy v x) y ≤ C y + Nat.card κ * (b + e) + σ := by
  let δ := e/(4*((q:ℝ)+2)+1)
  have hd' : 0 < δ := by unfold δ; positivity
  obtain ⟨f,H,hH,head,⟨m,non,fit,hi⟩,bill'⟩ := ArcCost.cover_band v
    (show 1 < (q:ℝ) by exact_mod_cast (Fact.out : q.Prime).one_lt)
    hA hd' lev hρ hp bound hg0 hAv budget
  let t := 2*H * (q-1 : ℕ) / δ
  have hq : 0 < q-1 := Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt
  have ht : 0 < t := by unfold t; positivity
  have both := extend_band hX x (head.trans (hg0 _)) hd bill' pay
  let z (i : κ) (e : E) := x e i
  let M (_ : κ) := m
  have price := both ht M z (fun _ => f) hd'
    (fun i => .inr (singleBand_mem x f i)) (fun _ => hi)
  let cost := fun V : View Plane E => J.toFamily.bose (RingHom.id (ZMod q)) t (V.maskBose M z)
  have step (V : View Plane E) (i : κ) :
      cost (V ⊔ View.copy v (z i)) ≤ cost V + value G δ := by
    have r := fit.copy J (V.applied_maskBose M z i) ht
    rw [show 2*H * (q-1 : ℕ) / t = δ by unfold t; field_simp] at r
    exact r
  let := Fintype.ofFinite κ
  have batch := View.price_join_le_add cost T (fun i => View.copy v (z i))
    (fun _ => value G δ) (fun W _ i => step W i)
  have split : View.copy v x = View.join (fun i => View.copy v (z i)) :=
    View.ext fun _ _ _ => ⟨fun h i e => congrFun (h e) i,
      fun h e => funext fun i => h i e⟩
  rw [←split,Finset.sum_const,Finset.card_univ,nsmul_value,← Nat.card_eq_fintype_card] at batch
  let V := T ⊔ View.copy v x
  have lower : base J V ≤ cost V + value G (-bill M t) := by
    have m := add_le_add_left (J.under_masks (RingHom.id (ZMod q)) V M z ht)
      (value G (-bill M t))
    rw [add_assoc,← value_add,add_neg_cancel,value_zero,add_zero] at m
    exact m
  have ready := lower.trans (add_le_add_left batch (value G (-bill M t)))
  rw [add_right_comm] at ready
  have e' := ready.trans (add_le_add_left price (value G (Nat.card κ*δ)))
  rw [add_value] at e'
  obtain ⟨_,ok⟩ := le_rows.mp e' () σ hσ
  filter_upwards [ok] with y ⟨_,_,hy⟩
  change J.center V y ≤ C y + Nat.card κ * (b+4*((q:ℝ)+2)*δ) + Nat.card κ * δ + 0 + σ at hy
  rw [add_zero,add_assoc (C y),← mul_add,show b+4*((q:ℝ)+2)*δ+δ = b+e by
    rw [add_assoc,← add_one_mul,show (4*((q:ℝ)+2)+1)*δ=e from mul_div_cancel₀ _ (by positivity)]] at hy
  exact hy

/-- The input band affects the list of Frobenius powers, but the final
power site and both row sites are scalar multiples of the requested vector. -/
theorem completion {J₂ : Ice G (ZMod 2)}
    {X : Batch 2 E} (hX : X.Finite) {C : Ω → ℝ} (pay : bound J₂ T X C)
    (x : E → κ → ZMod 2) (v : Plane)
    (g : PL) (hg : ∀ P, 0 ≤ g P)
    (hd : ∀ i, (paperDepth T X).Has ((paperDepth T X).ι (fun e => x e i)) g)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ P, 0 ≤ ρ P)
    (top : ∀ P, ‖P‖ = 1 → ρ P ≤ 1)
    (A : ℝ) (hA : 0 < A)
    (hAv : ∀ P, ⟪v, P⟫ ≤ A * ρ P) {e : ℝ} (he : 0 < e)
    {b : ℝ} (budget : ArcCost.Allowance ((ρ ⁻¹' Set.Icc 1 (2:ℝ)).indicator
      (fun P => max (⟪v, P⟫ - g P) 0)) b)
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ y in G, J₂.center (T ⊔ View.copy v x) y ≤ C y + Nat.card κ * (b + e) + σ := by
  let r := (Pair.mk v 0).pl
  have eq (P) : r P = ⟪v,P⟫ := by simp [r,Pair.apply_def]
  have hr : r.Homog := by
    intro t _ P
    rw [eq,eq,real_inner_smul_right]
  let M := 4*A
  have mp : 0 < M := by unfold M; positivity
  let y := ArcCost.Axis.level r M
  have hcap (P) : 4*y P ≤ ρ P :=
    ArcCost.Axis.level_cap hA hp (fun p => (eq p).le.trans (hAv p)) P
  let ε := min 1 (e/(8*(1+2*M)))
  have ep : 0 < ε := by unfold ε; positivity
  have es : ε ≤ 1 := min_le_left ..
  have paid : 4*ε*(1+2*M) ≤ e/2 := by
    have l : ε ≤ e / (8*(1+2*M)) := min_le_right ..
    linarith only [(le_div_iff₀ (by positivity)).mp l]
  obtain ⟨n,answer⟩ := ArcCost.Axis.place hρ hp top hr hg mp hcap ep es
    (D:=b) (by simp only [ArcCost.bandCost,eq]; exact budget)
  have lev (P) : y P = max (⟪v,P⟫ / M) 0 := by
    unfold y
    rw [ArcCost.Axis.level_apply,eq,←max_div_div_right mp.le,zero_div]
  have cap (P) : ⟪v,P⟫ ≤ M*y P :=
    (eq P).symm.le.trans ((le_max_left ..).trans_eq (ArcCost.Axis.level_id mp r P).symm)
  have bill : ArcCost.Allowance ((y ⁻¹' Set.Icc 1 (↑(2:ℕ):ℝ)).indicator
      (fun P => max (⟪v,P⟫ - ArcCost.Axis.lift r g ε n P) 0)) (b+e/2) := by
    have h := answer.mono (add_le_add_right paid b)
    simp only [ArcCost.bandCost,eq] at h
    rw [Nat.cast_ofNat]
    exact h
  have a := onAxis hX pay x v (ArcCost.Axis.lift r g ε n) (ArcCost.Axis.lift_nn hg n)
    (fun i => ArcCost.Axis.lift_read _ (hd i) _ _ _) (ArcCost.Axis.level_hom hr M)
    (ArcCost.Axis.level_nn mp r) (fun p l => by linarith only [hcap p,top p l])
    M mp lev cap (half_pos he) bill hσ
  rw [add_assoc b,add_halves] at a
  exact a

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
