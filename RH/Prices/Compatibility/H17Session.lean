-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Profiles.H17Pick

/-! A request consists of one fixed target and a finite list of auxiliary
columns. The list can be enlarged and the admissible error reduced.
All constraints on the cold fee are requested before it is chosen. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting
open scoped Classical

namespace Desk
variable {K : Subfield ℂ} [NumberField K] (d : Desk K) (Z : Kit K)

lemma rate_pos_real : 0 < (d.rate:ℝ) := by exact_mod_cast d.rate_pos

def requests : Filter (d.PageData Z) where
  sets := {U | ∃ ε : ℝ, 0 < ε ∧ ∃ T : Finset (Obj K d.S),
    ∃ A : Finset (Depth.Instruction Z d.S), ∀ᶠ p in Filter.map d.inUnits (Watch.paper Z),
    ∀ a : d.PageData Z, a.p = p → a.h ≤ ε → T.erase 0 ⊆ a.F → A ⊆ a.ops → a ∈ U}
  univ_sets := ⟨1,one_pos,∅,∅,Eventually.of_forall fun _ _ _ _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨ε,e,T,A,u⟩ sub
    exact ⟨ε,e,T,A,u.mono fun p h a ha hn ht ha' => sub (h a ha hn ht ha')⟩
  inter_sets := by
    rintro _ _ ⟨ε,e,T,A,u⟩ ⟨δ,f,S,B,v⟩
    refine ⟨min ε δ,lt_min e f,T ∪ S,A ∪ B,(u.and v).mono ?_⟩
    exact fun p h a ha hn ht ha' =>
      ⟨h.1 _ ha (hn.trans (min_le_left ..)) ((Finset.erase_subset_erase _ Finset.subset_union_left).trans ht)
          (Finset.subset_union_left.trans ha'),
        h.2 _ ha (hn.trans (min_le_right ..)) ((Finset.erase_subset_erase _ Finset.subset_union_right).trans ht)
          (Finset.subset_union_right.trans ha')⟩

lemma need (i : Obj K Plane) (hi : i ≠ 0) : ∀ᶠ a in d.requests Z, d.project i ∈ a.F :=
  ⟨1,one_pos,{d.project i},∅,Eventually.of_forall fun _ _ _ _ ht _ =>
    ht (Finset.mem_erase.mpr ⟨(Obj.map_eq_zero _ _).not.mpr hi,Finset.mem_singleton_self _⟩)⟩

lemma request (u : Depth.Instruction Z d.S) : ∀ᶠ a in d.requests Z, u ∈ a.ops :=
  ⟨1,one_pos,∅,{u},Eventually.of_forall fun _ _ _ _ _ ht => ht (Finset.mem_singleton_self _)⟩

lemma size {δ : ℝ} (hd : 0 < δ) : ∀ᶠ a in d.requests Z, a.h ≤ δ :=
  ⟨δ,hd,∅,∅,Eventually.of_forall fun _ _ _ hn _ _ => hn⟩

lemma need_fee {P : (Obj K Plane → ℝ) → Prop} (ok : ∀ᶠ p in Watch.paper Z, P p) :
    ∀ᶠ a in d.requests Z, ∃ p, a.p = d.inUnits p ∧ P p :=
  ⟨1,one_pos,∅,∅,eventually_map.mpr (ok.mono fun p h _ e _ _ _ => ⟨p,e,h⟩)⟩

theorem obtain_page (funded : PanelFunded Z)
    {P : d.PageData Z → Prop} (ok : ∀ᶠ a in d.requests Z, P a) :
    ∀ᶠ p in Watch.paper Z, ∃ a : d.PageData Z, a.p = d.inUnits p ∧ P a := by
  obtain ⟨ε,hε,T,A,good⟩ := ok
  let F := insert (d.project d.target) (T.erase 0)
  have live : ∀ i ∈ F, i ≠ 0 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|u
    · exact (Obj.map_eq_zero _ _).not.mpr (Raw.obj_ne.mpr d.live)
    exact (Finset.mem_erase.mp u).1
  let Q := ⌈1/ε⌉₊
  have top : 1/ε ≤ (Q:ℝ) := Nat.le_ceil _
  have pos : 0 < (Q:ℝ) := (by positivity : 0 < 1/ε).trans_le top
  filter_upwards [eventually_map.mp good,funded d F A live (Finset.mem_insert_self ..) Q (Nat.cast_pos.mp pos)]
    with p h ⟨a,eq,q,mem,steps⟩
  refine ⟨a,eq,h a eq ?_ (mem.symm ▸ Finset.subset_insert ..) steps.ge⟩
  rw [PageData.h,q,div_le_iff₀ pos,mul_comm]
  exact (div_le_iff₀ hε).mp top

namespace PageData
variable {d Z} (a : d.PageData Z)
def H (i : Obj K Plane) := a.p i * Real.log 2
def P (v : d.s) (i : Obj K Plane) := Depth.quoteAt v.val a.h (a.code v) (d.project i)
end PageData

end Desk
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
