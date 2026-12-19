module
public import RH.Prices.Market.RowSplit

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open TensorHeight.Spool TensorHeight.Request
variable {K S T B : Type} [Field K] [NumberField K] [TensorHeight.Rows K]

open Cube
open ShortFit.Batch (gridTensor grid_live)

structure Offer (K S : Type) [Finite S] [Field K] [NumberField K] [TensorHeight.Rows K] (γ : ℝ) where
  tile : Obj K S
  live : tile ≠ 0
  tests : Finset (Obj K S × ℝ)
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T : Type} (f : S → T) : Program (Obj.map f tile) (-1)
  fee {T : Type} (f : S → T) (p : InsertRows.Rows K T) (α : ℝ) (ε : Price K T → ℝ)
    (pos : 0 ≤ α) :
    (∀ᶠ a in p.rows, ∀ x ∈ tests, a (Obj.map f x.1) + label a f ≤ α*x.2 + ε a) →
    Bill (bond f) p (α*slope) (fun a => α*(γ-20)+ε a)

variable [Finite S] {X : Type} [Fintype X] {L : Layout S X} {v : X → K}
def quote_sale {j : ℕ} (hn : (Raw.of L v).obj ≠ 0)
    (hv : IntegralEntries v) {u : LocalIndex K → ℝ} (hu : tax u ≤ -1)
    {r : ℝ} (hr : 0 ≤ r) {M N : ℕ}
    (e : LocalIndex K → X → K)
    (split : ∀ t, LocalBound t (e t) (u t - 1 - M) ∧
      LocalBound t (v-e t) (u t - 1 + N)) :
    Offer K S j := by
  let Z := (Raw.of L v).obj
  let R := fun t => (Raw.of L (v-e t)).obj
  let g : ℝ := j
  let tests := quotes L v e j r M N
  have supp {T : Type} (f : S → T) : (L.map f).supp ⊆ Set.range f := by
    rw [Layout.supp_map]
    exact Set.image_subset_range _ _
  let w (t : LocalIndex K) (i : Bool) := if i then v-e t else e t
  let d (_ : LocalIndex K) (i : Bool) := if i then (N:ℤ) else -(M:ℤ)
  let bond {T : Type} (f : S → T) : Program (Obj.map f Z) (-1) := by
    refine ⟨X,L.map f,v,.refl _,1,TensorHeight.Basis.two hv u hu w d
      (by simp [w]) (fun t i => ?_)⟩
    cases i with
    | false => simpa [w,d,sub_eq_add_neg] using (split t).1
    | true => simpa [w,d] using (split t).2
  refine ⟨_, hn, tests, _, hr, bond, ?_⟩
  intro T f p α ε pos track
  have read (X : Obj K S) (b : ℝ) (m : (X,b) ∈ tests) :
      Fee p (Obj.map f X) (fun a => α*b+ε a-label a f) := by
    intro _
    filter_upwards [track] with a all
    exact le_sub_iff_add_le.mpr (all _ m)
  have main : Fee p (Obj.map f Z) (fun a => α*(g-20+r*M)+ε a-label a f) :=
    read Z _ (Finset.mem_insert_self ..)
  have rest (t : LocalIndex K) : Fee p (Obj.map f (R t)) (fun a => α*(g-20-r*N)+ε a-label a f) := by
    intro nz
    exact read (R t) (g-20-r*N) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ t,by simpa using nz⟩))) nz
  intro n _ t k nz
  have fee := FiniteStock.split (v:=v) (p:=p) (g:=g) (ε:=ε) (N:=N) (supp f) (e t)
    pos hr main (rest t) k nz
  filter_upwards [fee] with y bound
  change y (Raw.of ((L.map f).pow n) (binaryPart (w t) k)).obj +
    α*r*((k.val*(N:ℤ) + ((n:ℤ)-k.val)*(-(M:ℤ)) : ℤ):ℝ) ≤ n*(α*(g-20)+ε y)
  exact le_sub_iff_add_le.mp bound


variable {γ : ℝ} {A : Type}

omit [Finite S] [NumberField K] [TensorHeight.Rows K] in
lemma offsets {F J U : Type*} (q : Filter F) (s : Finset U)
    (cost : F → J → U → ℝ) [Fintype J] (limit : ℝ) (nn : 0 ≤ limit)
    (off : ∀ᶠ p in q, ∃ e : J → ℝ, (∑ j, e j) ≤ limit ∧ ∀ j, ∀ a ∈ s, cost p j a ≤ e j) :
    ∃ b : J → F → ℝ, (∀ᶠ p in q, (∑ j, b j p) ≤ limit) ∧
      ∀ᶠ p in q, ∀ j, ∀ a ∈ s, cost p j a ≤ b j p := by
  by_cases h : s.Nonempty
  · refine ⟨fun j p => s.sup' h (cost p j),?_,?_⟩
    · filter_upwards [off] with p v
      obtain ⟨e,k,t⟩ := v
      exact (Finset.sum_le_sum fun j _ => Finset.sup'_le h _ (t j)).trans k
    exact Eventually.of_forall fun p j a ha => Finset.le_sup' (cost p j) ha
  refine ⟨fun _ _ => 0, ?_,?_⟩
  · simpa using (Eventually.of_forall (f:=q) (fun _ => nn))
  exact Eventually.of_forall fun _ _ x hx => (h ⟨x,hx⟩).elim

set_option maxHeartbeats 850000 in
theorem grid_budget [Finite B] (sale : Offer K S γ) (d : Device K S A) {C₀ : ℕ}
    (binary : BinaryProduct d.scaffold.obj (C₀*d.J)) (f : A → B) :
    ∃ r : Program (Obj.map (Sum.map f id) (gridTensor d sale.tile))
      (d.J*((C₀:ℝ)*((1/2:ℝ)/total K) - d.N)),
    ∀ (p : InsertRows.Rows K (B ⊕ d.X)) (u : ℝ), 0 ≤ u →
      (∀ᶠ a in p.rows, let q := a ∘ Obj.map (Sum.map f (id : d.X → d.X))
        ∃ e : d.Tile → ℝ, (∑ i, e i) ≤ u*d.N*d.J ∧
          ∀ i, ∀ x ∈ sale.tests, d.N * (q (d.place i x.1) + label q (Sum.inr ∘ d.tile i)) ≤
            u*x.2 + e i) →
      Bill r p (u/d.N*sale.slope) (fun a => a (Obj.map (Sum.map f id) d.scaffold.obj) +
        u*d.J*(γ-19)) := by
  let F := Sum.map f (id : d.X → d.X)
  change ∃ r : Program (Obj.map F (gridTensor d sale.tile)) _, _
  let mapTile (i : d.Tile) := F ∘ (Sum.inr ∘ d.tile i)
  have eq : Obj.map F (gridTensor d sale.tile) = Obj.map F d.scaffold.obj *
      ∏ i, Obj.map (mapTile i) sale.tile := by
    simp only [gridTensor, Device.place, map_mul,map_prod,Obj.map_map,mapTile]
  rw [eq]
  obtain ⟨scaf,scafPaid⟩ := scaffold d.scaffold binary F
  obtain ⟨row,rowPaid⟩ := tile_product (fun i => Obj.map (mapTile i) sale.tile)
    (fun _ => -1) (fun i => sale.bond (mapTile i)) Finset.univ
  have enough : ((C₀ * d.J : ℕ):ℝ) * ((1/2:ℝ)/total K)
      + (∑ _i : d.Tile, (-1:ℝ)) ≤ d.J*((C₀:ℝ)*((1/2:ℝ)/total K) - d.N) := by
    rw [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul]
    exact le_of_eq (by ring)
  refine ⟨(scaf.mul row).mono enough,?_⟩
  intro q u pos all
  have n : (0:ℝ) < d.N := Nat.cast_pos.mpr d.Npos
  let α := u/(d.N:ℝ)
  let cost (a : Price K (B ⊕ d.X)) (i : d.Tile) (x : Obj K S × ℝ) :=
    d.N * (a (Obj.map (mapTile i) x.1) + label a (mapTile i)) - u*x.2
  have ok : ∀ᶠ p in q.rows, ∃ e : d.Tile → ℝ, (∑ j, e j) ≤ u*d.N*d.J ∧
      ∀ j, ∀ a ∈ sale.tests, cost p j a ≤ e j := by
    filter_upwards [all] with a m
    obtain ⟨e,h,k⟩ := m
    refine ⟨e,h,fun i x hx => sub_le_iff_le_add'.mpr ?_⟩
    have t := k i x hx
    simp only [Device.place,label,Function.comp_apply,Obj.map_map,← Raw.map_obj,
      Raw.map_label] at t
    exact t
  obtain ⟨e,total,all⟩ := offsets q.rows sale.tests cost (u*d.N*d.J) (by positivity) ok
  have s := scafPaid q (α*sale.slope) (fun a => a (Obj.map F d.scaffold.obj))
    (Eventually.of_forall fun _ => le_rfl)
  have t := rowPaid q (α*sale.slope) (fun i a => α*(γ-20)+e i a/d.N) (fun i =>
    sale.fee (mapTile i) q α (fun a => e i a/d.N) (div_nonneg pos n.le) (by
      filter_upwards [all] with a h x hx
      rw [show α = u/(d.N:ℝ) from rfl,div_mul_eq_mul_div,← add_div,le_div_iff₀ n,mul_comm]
      exact sub_le_iff_le_add'.mp (h i x hx)))
  refine (s.join t).raise enough ?_
  filter_upwards [total] with a bound
  apply add_le_add le_rfl
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,d.card,
    nsmul_eq_mul,Nat.cast_mul,← Finset.sum_div]
  unfold α
  field_simp
  linarith only [bound]

end FiniteStock
