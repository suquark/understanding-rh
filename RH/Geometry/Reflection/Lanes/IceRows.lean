import RH.Geometry.Reflection.Lanes.StickPartition
import RH.Geometry.Reflection.Lanes.IceTypes
import RH.Geometry.Reflection.Lanes.IceRates
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real Equiv
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

open AffineRows FixedLength
variable {S : Finset Plane} [Nonempty ↥S]

section
variable {X I : Type} [Finite X] [Nonempty X] [Fintype I] [Nonempty I]
theorem short
    (o : 0 ∈ S) (v : I → X → K) (htip : tip ∉ S) (nz : cv S v ≠ 0)
    (D : X → X → K) (H : AddSubgroup (X → X → K)) [Fintype H]
    (cover : ∀ i, (fun x y => v i x * v i y) - D ∈ H) :
    ∀ᶠ a in G, 2 * (J.score a (cv S v) - Flat.width S * bits I - 2) ≤
      perLane J a (Fintype.card ↥H * Nat.card I) (spanWire K S (X ⊕ X)).obj := by
  let d := Nat.card I
  have hd : 0 < d := Nat.card_pos
  let f : (Fin d → I) → Types I d := fun x => ⟨wordType x,x,rfl⟩
  have onto : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have : Nonempty (Types I d) := ⟨f (fun _ => Classical.arbitrary I)⟩
  let u := expand v (id : (Fin d → I) → _)
  have hu : cv S u = cv S v ^ d := by
    simpa only [Fintype.card_fin] using cv_pow S v (Fin d)
  let B (a : Ω) := perLane J a (Fintype.card ↥H*d) (spanWire K S (X ⊕ X)).obj
  have each (t : Types I d) : ∀ᶠ a in G,
      J.score a (cv S (fun i : {i // f i = t} => u i.val)) - Flat.width S * bits {i // f i = t} ≤
        d * B a / 2 := by
    let e : {x // f x = t} ≃ WordsOf t.val :=
      { toFun x := ⟨x.val,congrArg Subtype.val x.property⟩
        invFun y := ⟨y.val,Subtype.ext y.property⟩
        left_inv x := rfl
        right_inv y := rfl }
    have eq : cv S (fun i : {i // f i = t} => u i.val) = cvType S v t.val :=
      tagObj_reindex (ctr S) (Layout.atom tip (Fin d → X))
        (expand v (Subtype.val : WordsOf t.val → Fin d → I)) e
    have : Nonempty (WordsOf t.val) := ⟨⟨_, t.property.choose_spec⟩⟩
    rw [eq,bits_congr e]
    filter_upwards [price_type J v htip hd t.val D H cover] with a h
    unfold B
    linarith only [h]
  have h := LocalMirror.IceLane.partition J o u f onto (by rw [hu];exact pow_ne_zero _ nz)
    (B:=fun a => d * B a / 2) each
  rw [hu,bits_fun,Nat.card_fin] at h
  filter_upwards [h,J.score_pow nz d] with a k e
  rw [e] at k
  unfold B at k
  have small : bits (Types I d) ≤ 2 * (d : ℝ) := type_bits I
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hd)
  linarith only [k,small]

end

/-- Section 14, the cost of the wire through the two planes.
At every positive length N the restriction compares b copies of the target u
with a binary wires in parallel. The gain of the old factors is measured
in bits. The row matrix and its length have not been chosen yet. -/
theorem wire_budget {a b N : ℕ} (posN : 0 < N)
    {x y z t : Obj K Plane} (nx : x ≠ 0) (ny : y ≠ 0)
    (nz : z ≠ 0) (nt : t ≠ 0) {u : Obj K (Pages S)}
    (ro : ((route K S)^a * Obj.map (page1 S) y * Obj.map (page2 S) t * u^b).Res
         ((spanWire K S (Fin 2)).obj^a * Obj.map (page1 S) x * Obj.map (page2 S) z))
    {M σ : ℝ} (profit : ∀ᶠ c in G,
      J.score c y + J.score c t + b*M + a*σ < J.score c x + J.score c z) :
    ∀ᶠ c in G, perLane J c N ((spanWire K S (Fin 2)).obj^a) + b*M + a*σ <
      2*a + b * perLane J c N u := by
  let W := (spanWire K S (Fin 2)).obj
  have nk : W^a ≠ 0 := pow_ne_zero a (Raw.edge_ne K (page1 S tip) (page2 S tip) (Fin 2))
  have nd := pow_ne_zero a (show route K S ≠ 0 from mul_ne_zero (by simp) (by simp))
  have b₁ : W^a * Obj.map (page1 S) x ≠ 0 := mul_ne_zero nk (by simpa using nx)
  have b₂ : (route K S)^a * Obj.map (page1 S) y ≠ 0 := mul_ne_zero nd (by simpa using ny)
  filter_upwards [profit,per_route J (S:=S) posN,per_res J (N:=N) ro,
    per_mul J (N:=N) ((route K S)^a * Obj.map (page1 S) y * Obj.map (page2 S) t) (u^b),
    per_pow J (N:=N) u b, per_pow J (N:=N) (route K S) a,
    per_factor J posN b₁ nz (.inr rfl),per_factor J posN nk nx (.inl rfl),
    per_factor J posN b₂ nt (.inr rfl),per_factor J posN nd ny (.inl rfl)]
      with c pay line res m p bnd t₁ t₂ t₃ t₄
  have cost := res.trans (m.trans (add_le_add le_rfl p))
  rw [t₁,t₂,t₃,t₄] at cost
  rw [line] at bnd
  change perLane J c N (W ^ a) + b*M + a*σ < _
  linarith only [bnd,cost,pay]

variable [Fintype K]

/-- Section 14, the wire lower bound. The h rows have 2^s entries each.
The length is h times the order of the group of matrix shifts.
We send g parallel wires of size 2^a using that same permutation. -/
theorem wire_target (htip : tip ∉ S) (origin : 0 ∈ S)
    {a j s : ℕ} (ha : 0 < a) (v : Word j → Word s → K)
    {x y : Obj K Plane} (ns : x ≠ 0) (ri : (y * cv S v).Res x)
    {σ : ℝ} (pos : 0 < σ) (small : σ ≤ 1) (room : 4*a+8 < s*σ)
    (surplus : ∀ᶠ c in G, J.score c y + Flat.width S * bits (Word j) +
      s*(1-σ/4) < J.score c x) :
    ∀ᶠ c in G, (2-σ)*a ≤ perLane J c (sampleLength v (Nat.card (Word j)))
      ((spanWire K S (Fin 2)).obj^a) := by
  let g := s/a+1
  have fitBits : s < a*g := by
    unfold g
    rw [mul_add,mul_one,mul_comm a (s/a)]
    exact Nat.lt_div_mul_add ha
  let h := Nat.card (Word j)
  let D := Word s
  let W := (spanWire K S (Fin 2)).obj
  have fit : ((W ^ a) ^ g).Res (spanWire K S (D ⊕ D)).obj := by
    unfold W spanWire
    rw [Raw.edge_pow, Raw.edge_pow, Raw.edge_label, Raw.edge_label]
    apply Raw.label_le_bits
    rw [bits_le_iff, rpow_bits, Nat.cast_le, Fintype.card_sum]
    simp only [D, Word, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    rw [← two_mul,← pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0 < 2) fitBits
  let C := fun x y => v 0 x * v 0 y
  let H := shifts v
  let := Fintype.ofFinite H
  let N := Fintype.card ↥H * h
  have low := short J origin v htip (right_ne_zero_of_mul (ri.ne ns))
    C H (fun i => AddSubgroup.subset_closure ⟨i,rfl⟩)
  have used : (g:ℝ)*a ≤ s + a := by
    unfold g
    push_cast
    have div : ((s/a:ℕ):ℝ)*a ≤ s := by exact_mod_cast Nat.div_mul_le_self s a
    linarith
  have gap := mul_le_mul_of_nonneg_right used (show 0 ≤ 2-σ by linarith)
  filter_upwards [surplus,low,per_res J (N:=N) fit,per_pow J (N:=N) (W^a) g,
    J.score_res ri,score_mul_le J y (cv S v)] with c gain sh l f ord add
  rw [sampleLength,Nat.card_eq_fintype_card]
  change (2-σ)*a ≤ perLane J c N (W ^ a)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < g by unfold g; positivity)
  linarith only [sh.trans (l.trans f),ord.trans add,gain,gap,room,
    mul_pos (show 0 < (a:ℝ) by positivity) pos]

end LocalMirror.IceLane
end
