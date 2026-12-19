import RH.Geometry.Reflection.Lanes.StickMaximum
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

open scoped RealInnerProductSpace

lemma tip_width {S : Finset Plane} (origin : 0 ∈ S) :
    Flat.width S ≤ Flat.width (insert tip S) ∧ Flat.width (insert tip S) ≤ Flat.width S + 1 := by
  constructor
  · apply (Flat.Cap.planar _).compare (Flat.Cap.planar _)
    intro g
    rw [Flat.Cap.ins ⟨0,origin⟩]
    exact le_max_right ..
  have eq : Flat.width {tip,0} = 1 := by rw [Flat.Cap.width_pair]; simp
  rw [← eq]
  apply (Flat.Cap.planar _).compare ((Flat.Cap.planar S).add (Flat.Cap.planar {tip,0}))
  intro g
  rw [Flat.Cap.ins ⟨0,origin⟩,Flat.Cap.ins (Finset.singleton_nonempty _),Flat.Cap.support_one]
  have h := Flat.Cap.le_support origin g
  simp only [inner_zero_left] at h ⊢
  exact max_le ((le_max_left ..).trans (le_add_of_nonneg_left h))
    (le_add_of_nonneg_right (le_max_right ..))

lemma partition {X I L : Type} [Finite X] [Fintype I] [Nonempty I]
    [Fintype L] [Nonempty L] {S : Finset Plane} [Nonempty ↥S] (origin : 0 ∈ S)
    (v : I → X → K) (f : I → L) (onto : Function.Surjective f)
    (_nz : cv S v ≠ 0) {B : Ω → ℝ}
    (each : ∀ a, ∀ᶠ u in G, J.score u (cv S (fun i : {i // f i = a} => v i.val)) -
      Flat.width S * bits {i // f i = a} ≤ B u) :
    ∀ᶠ u in G, J.score u (cv S v) - Flat.width S * bits I ≤ B u + bits L := by
  let P := Layout.atom tip X
  let M := P.prod (Layout.shared (ctr S) I)
  have hs : M.supp ⊆ Set.range (FixedLength.sites S) := by
    rintro s ⟨_, _, h⟩
    by_contra k
    exact h ⟨fun e => (k ⟨none, e.symm⟩).elim, fun i e => (k ⟨some i, e.symm⟩).elim⟩
  let u (a : L) := tag S (fun i => if f i = a then v i else 0)
  let c := Classical.arbitrary ↥S
  have h : tag S v = ∑ a, u a := by
    funext (x, r)
    simp only [u, Finset.sum_apply, tag_formula _ _ _ c]
    split
    · simp [ite_apply]
    · simp
  let len (a : L) := bits I - bits {i // f i = a}
  have kraft : ∑ a, (2:ℝ)^(-len a) ≤ 1 := by
    have ne (a : L) : Nonempty {i // f i = a} := by
      obtain ⟨i,h⟩ := onto a
      exact ⟨⟨i,h⟩⟩
    simp only [len,neg_sub,Real.rpow_sub (by norm_num : (0:ℝ)<2),rpow_bits,← Finset.sum_div]
    apply (div_le_one (by positivity)).mpr
    simpa using (Fintype.sum_fiberwise f (fun _ => (1:ℝ))).le
  have sub : M.supp ⊆ ↑(insert tip S) := by
    rintro x hx
    obtain ⟨(_|i),rfl⟩ := hs hx
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem i.property
  have nn (a : L) : 0 ≤ len a := by
    have : Nonempty {i // f i = a} := by
      obtain ⟨i,h⟩ := onto a
      exact ⟨⟨i,h⟩⟩
    apply sub_nonneg.mpr
    rw [bits_le_iff,rpow_bits]
    exact_mod_cast Fintype.card_le_of_injective (Subtype.val : {i // f i = a} → I) Subtype.val_injective
  obtain ⟨k,j⟩ := tip_width origin
  suffices all : ∀ a, ∀ᶠ z in G, J.score z (Raw.of M (u a)).obj +
      Flat.width S * len a ≤ B z + Flat.width S * bits I by
    change ∀ᶠ z in G, J.score z (Raw.of M (tag S v)).obj - _ ≤ _
    rw [h]
    filter_upwards [weighted J (Finset.insert_nonempty ..) M sub u (J.laws.nn S ⟨0,origin⟩)
      k len nn kraft (fun z => B z + Flat.width S * bits I) all] with z r
    linarith only [r,mul_le_mul_of_nonneg_right j (bits_nonneg L)]
  intro a
  let Ia := {i // f i = a}
  let e (z : X × (S → Ia)) : X × (S → I) := (z.1, fun c => z.2 c)
  have he : (P.prod (Layout.shared (ctr S) Ia)).Local M e :=
    fun _ _ _ h => ⟨h.1, fun _ h' => congrArg Subtype.val (h.2 _ h')⟩
  have inj : Function.Injective e :=
    fun _ _ h => Prod.ext (congrArg (@Prod.fst X (S → I)) h)
      (funext fun c => Subtype.ext (congrFun (congrArg Prod.snd h) c))
  have on (z) : u a (e z) = tag S (fun i : Ia => v i) z := by
    rcases z with ⟨x, r⟩
    simp only [u, e, tag_formula _ _ _ c, Subtype.val_inj, (r c).property, ite_true]
    split_ifs <;> rfl
  have off : ∀ z ∉ Set.range e, u a z = 0 := by
    rintro ⟨x, r⟩ hr
    rw [show u a _ = _ from tag_formula _ x r c]
    split
    · next h =>
        split
        · next h' =>
            exact (hr ⟨(x, fun _ => ⟨r c, h'⟩), Prod.ext rfl (funext h).symm⟩).elim
        · rfl
    · rfl
  have res : (cv S (fun i : Ia => v i.val)).Res (Raw.of M (u a)).obj :=
    (pad_table he inj on off).1
  filter_upwards [J.score_res res,each a] with z t b
  unfold len
  linarith only [t,b]

end LocalMirror.IceLane
end
