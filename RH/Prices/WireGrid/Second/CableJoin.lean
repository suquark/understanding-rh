module
public import RH.Prices.WireGrid.Second.CableWeave
public import RH.Prices.WireGrid.Second.EndJoin

/-! Connect the copies before affine comparison. Each copy retains its own
independent menu. Outer products by permutation are convenient for billing. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Finset
open scoped Classical Pointwise
namespace FiniteStock.Shifts.Second.Cable
open WireGrid
variable {K ι I T S B : Type} [Field K] [Fintype ι] [Nonempty ι] {n m h : ℕ}
  {R : Chart ι I n} {W : Menu K I}

def Joined (R : Chart ι I n) (g : Perms ι m → Cell ι m → I → T) : Prop :=
  ∀ e (j : Face e m) π (i : Fin m),
    g (route e i.castSucc π) (line e j i.castSucc) (R.right e) =
    g (route e i.succ π) (line e j i.succ) (R.left e)

lemma restrict_net (g : Perms ι m → Cell ι m → I → T) (anchor : Far.End ι → T)
    (link : Joined R g) :
    (∏ π, plugs K R (g π) anchor * ∏ c, Obj.map (g π c) (net K R.ends)).Res
      ((net K (Far.ends (univ : Finset (ι × ι)).toList anchor))^
        ((m+1)^(Fintype.card (ι × ι)-1)*Fintype.card (Perms ι m))) := by
  let edge (π : Perms ι m) (c : Cell ι m) (e : ι × ι) :=
    bit K (g π c (R.left e)) (g π c (R.right e))
  let x (e : ι × ι) (j : Face e m) (π : Perms ι m) (k : Fin (m+1)) :=
    g π (line e j k) (R.left e)
  let y (e : ι × ι) (j : Face e m) (π : Perms ι m) (k : Fin (m+1)) :=
    g π (line e j k) (R.right e)
  let turn (π : Perms ι m) (e : ι × ι) (j : Face e m) :=
    (bit K (x e j π 0) (anchor (e,false)) *
     bit K (y e j π (Fin.last m)) (anchor (e,true))) *
      ∏ k, bit K (x e j π k) (y e j π k)
  have cells (π) :
      plugs K R (g π) anchor * ∏ c, Obj.map (g π c) (net K R.ends) =
        ∏ e, ∏ j, turn π e j := by
    have mapped (c) : Obj.map (g π c) (net K R.ends) = ∏ e, edge π c e := by
      rw [Chart.ends,net_all,map_prod]
      simp only [bit,← Raw.map_obj,Raw.map_edge,edge]
    simp_rw [mapped]
    rw [plugs,prod_comm (f:=edge π),← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    rw [prod_cells e,← prod_mul_distrib]
  simp_rw [cells]
  rw [Far.ends,net_all,← prod_pow,prod_comm (f:=fun π e => ∏ j, turn π e j)]
  refine parallel Obj.Res (Obj.Res.refl _) (fun a b => a.mul b) fun e => ?_
  rw [prod_comm (f:=fun π j => turn π e j),Nat.mul_comm,pow_mul,←card_face e m,
    ←card_univ (α:=Face e m),←prod_const]
  exact parallel Obj.Res (Obj.Res.refl _) (fun a b => a.mul b) fun j =>
    weave (x e j) (y e j) (anchor (e,false)) (anchor (e,true)) (route e) (link e j)

theorem stitch (g : Perms ι m → Cell ι m → I → T) (anchor : Far.End ι → T)
    (old : Cert ((Menu.single (net K R.ends) (net_ne K _))^h) W) (link : Joined R g) :
    Menu.R ((Menu.single (net K (Far.ends (univ : Finset (ι × ι)).toList anchor))
              (net_ne K _))^(h*(m+1)^(Fintype.card (ι × ι)-1)*Fintype.card (Perms ι m)))
      (∏ π, (Menu.single (plugs K R (g π) anchor) (plugs_ne K R (g π) anchor))^h *
         ∏ c, Menu.map (g π c) W) := by
  have move : Menu.R
      (∏ π, (Menu.single (plugs K R (g π) anchor) (plugs_ne K R (g π) anchor))^h *
         ∏ c, Menu.map (g π c) (Menu.single (net K R.ends) (net_ne K _) ^ h))
      (∏ π, (Menu.single (plugs K R (g π) anchor) (plugs_ne K R (g π) anchor))^h *
         ∏ c, Menu.map (g π c) W) := by
    refine parallel Menu.R (Menu.compatible.refl _) (fun a b => Menu.compatible.mul a b)
      fun π => Menu.compatible.mul_left _ ?_
    exact parallel Menu.R (Menu.compatible.refl _) (fun a b => Menu.compatible.mul a b)
      (fun c => Menu.relocate old.sound (g π c))
  refine Menu.compatible.trans ?_ move
  apply Dominated.tx
  intro z hz
  rw [Menu.coe_pow,Menu.coe_single,Set.singleton_pow,Set.mem_singleton_iff] at hz
  subst z
  rw [Nat.mul_assoc,Nat.mul_comm h,pow_mul]
  refine ⟨_,?_,(restrict_net g anchor link).pow h⟩
  rw [← prod_pow]
  refine parallel (fun x U => x ∈ (U : Menu K T)) (Menu.mem_one.mpr rfl)
    (fun a b => Menu.mul_mem a b) fun π => ?_
  rw [mul_pow,← prod_pow]
  refine Menu.mul_mem (Menu.pow_mem ((Menu.mem_single _).mpr rfl) _) ?_
  refine parallel (fun x U => x ∈ (U : Menu K T)) (Menu.mem_one.mpr rfl)
    (fun a b => Menu.mul_mem a b) fun c => ?_
  exact Menu.mem_map.mpr ⟨_,Menu.pow_mem ((Menu.mem_single _).mpr rfl) h,map_pow ..⟩

/-- The lifted comparison has exactly the old fixed stations. Each hidden
site is now a list with one common order for all legs meeting at it. -/
theorem stitch_map (m : ℕ) (endAt : Far.End ι → B) (f : B → S)
    (old : Cert ((Menu.single (net K R.ends) (net_ne K _))^h) W) :
    let i := (Sum.inl : S → S ⊕ Y ι I m)
    let g := fun (π : Perms ι m) c => put S R (c,π)
    Menu.R (Menu.map (i ∘ f) ((Menu.single
      (net K (Far.ends (univ : Finset (ι × ι)).toList endAt))
      (net_ne K _))^(h*(m+1)^(Fintype.card (ι × ι)-1)*Fintype.card (Perms ι m))))
      (∏ π, (Menu.single (plugs K R (g π) (i ∘ f ∘ endAt)) (plugs_ne K R (g π) _))^h *
       ∏ c, Menu.map (g π c) W) := by
  intro i g
  have eq : Obj.map (i ∘ f) (net K (Far.ends (univ : Finset (ι × ι)).toList endAt)) =
      net K (Far.ends (univ : Finset (ι × ι)).toList (i ∘ f ∘ endAt)) := by
    simp only [Far.ends,net_all,map_prod,bit,← Raw.map_obj,Raw.map_edge,Function.comp_apply]
  rw [map_pow,Menu.map_single]
  have link : Joined R g := linked S R
  simpa only [eq] using stitch g (i ∘ f ∘ endAt) old link

end FiniteStock.Shifts.Second.Cable
end
