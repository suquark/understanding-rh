module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Joint.Wire

/-! Turn a bounded family of geometric rows into a quotation. The price of
one common bit is bounded once for the whole finite set of sites. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open ShortFit Filter Real Unfixed InsertRows
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet.Dynamic
variable {K I : Type} [Field K] {F : Filter (Obj K I → ℝ)} [Fintype I]

abbrev commonLabel (K I : Type) [Field K] [Fintype I] :=
  (Raw.label K (id : I → I) Bool).obj

/-- The comparison can return a zero summand. In that case its price is
zero, so any nonzero summand pays the bill by nonnegativity. -/
lemma sum_term (law : Sheet F id) {C : ℝ} (nn : 0 ≤ C)
    (cost : ∀ᶠ p in F, p (commonLabel K I) ≤ C)
    {Y : Type} [Finite Y] (L : Layout I Y) (t : Bool → Y → K) (nz : (∑ j,t j) ≠ 0) :
    ∀ᶠ p in F, ∃ j, t j ≠ 0 ∧
      p (Raw.of L (∑ i,t i)).obj ≤ p (Raw.of L (t j)).obj + C := by
  obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! h
    exact nz (Finset.sum_eq_zero fun i _ => h i)
  let z := commonLabel K I
  let y := fun j => (Raw.of L (t j)).obj * z
  have live : (Raw.of L (∑ j,t j)).obj ≠ 0 := Raw.obj_ne.mpr nz
  let V : Menu K I := ⟨Set.range y,Set.finite_range _,y i,Set.mem_range_self _,
    mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩
  have hit := law.tx live (.plus L t id (by simp) V live (fun _ => Set.mem_range_self _))
  have each (j) : ∀ᶠ p in F, ∃ k, t k ≠ 0 ∧ p (y j) ≤ p (Raw.of L (t k)).obj+C := by
    by_cases h : t j = 0
    · have zero : y j = 0 := by unfold y; rw [Raw.obj_zero.mpr h, zero_mul]
      filter_upwards [law.zero,law.nonneg (Raw.of L (t i)).obj] with p e n
      exact ⟨i,hi,by rw [zero,show p 0 = 0 from e];exact add_nonneg n nn⟩
    filter_upwards [law.mul (x:=(Raw.of L (t j)).obj) (Raw.obj_ne.mpr h)
      (show z ≠ 0 from Raw.label_ne _ _ _),cost] with p m b
    exact ⟨j,h,m.trans_le (add_le_add_right b _)⟩
  filter_upwards [hit,eventually_all.mpr each] with p h b
  obtain ⟨_,⟨j,rfl⟩,le⟩ := h
  obtain ⟨k,hk,u⟩ := b j
  exact ⟨k,hk,le.trans u⟩

def ofSheet (law : Sheet F id) (cap : Bounded F) :
    Quotation F (.trivial : AbsoluteValue K ℝ) (fee (I:=I)) where
  money L T p := p (Raw.of L T).obj
  σ := 1
  loss := max (cap (commonLabel K I)).choose 0
  slack_nn := zero_le_one
  loss_nn := le_max_right ..
  self i := (pseudo law).mono fun p d => by rw [fee,d.self,zero_div]
  comm i j := Eventually.of_forall fun p => by rw [fee,fee,distTable,distTable,Raw.edge_symm]
  nn i j := (law.nonneg (Raw.edge K i j (Fin 2)).obj).mono fun _ h =>
    div_nonneg h (log_pos (by norm_num : (1:ℝ) < 2)).le
  comap := by
    intro Y A _ _ L e T p
    apply congrArg p
    apply Raw.obj_eq.mpr
    exact .inl ⟨e,fun _ _ _ h => h,fun x => by change T x = T (e.symm (e x));simp⟩
  product := by
    intro Y R _ _ L M T U nt nu
    exact law.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj)
      (Raw.obj_ne.mpr nt) (Raw.obj_ne.mpr nu)
  wired := fun i j U _ _ => edge_close law cap i j U zero_lt_one
  power := by
    intro Y _ L T _ n
    have h := law.pow (Raw.of L T).obj n
    rw [←Raw.power_obj] at h
    exact h
  bounded := by
    intro Y _ L T _
    obtain ⟨b,h⟩ := cap (Raw.of L T).obj
    refine ⟨b,?_⟩
    filter_upwards [h,law.nonneg (Raw.of L T).obj] with p hp nn
    exact (abs_of_nonneg nn).trans_le hp
  via_table := by
    intro Y R A _ _ _ L M N T U _ _ f g hf hg _ e
    rw [funext e]
    exact law.res (x := (Raw.of L T).obj)
      (y := (Raw.of M (fun i => ∑ j,T (f (i,j)) * g (i,j))).obj)
      (Layout.res_pull_contract (N:=N) T hf hg)
  sum_hit := sum_term law (le_max_right ..)
    ((cap (commonLabel K I)).choose_spec.mono fun _ h => h.trans (le_max_left ..))

lemma wire_money (law : Sheet F id) (cap : Bounded F) {J : Type} (f : J → I)
    (a b : J) (p : Obj K I → ℝ) :
    (ofSheet law cap).money ((Layout.wire a b (Fin 2)).map f) (wire (Fin 2) K) p =
      distTable p (f a) (f b) := by
  change p ((Raw.edge K a b (Fin 2)).map f).obj = _
  rw [Raw.map_edge]
  rfl

end Certified.Kit.LocalSheet.Dynamic
end
