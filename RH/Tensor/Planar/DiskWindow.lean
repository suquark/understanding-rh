module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Planar.DiskBasic

/-!
# Substitution in panels

Choose disjoint connected windows in a panel and list the cut darts of
each window in an order satisfying the `Map.OpenLift` property (availability
of such an order is dealt with elsewhere). We show the map resulting from
replacing such windows by disks with corresponding boundary again satisfies
the disk identity. We work with a named family of windows and fixed wiring.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed (s : Fin k) : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)

namespace Window
open Map

attribute [instance] finite nonempty

variable {b : ℕ}

section
variable {k : ℕ}

inductive Subs (old : Window b k) : Window b k → Prop
  | refl : Subs old old
  | replace (newW : Window b k)
      (emptyOld : ∀ v, old.terminal v = none)
      (emptyNew : ∀ v, newW.terminal v = none)
      (lift : Nonempty (old.G.OpenLift (List.ofFn old.stub)))
      (disk : newW.G.Disk (List.ofFn newW.stub)) : Subs old newW

private theorem Subs.pull {old newW : Window b k} (h : Subs old newW)
    {u : Dart newW.V → Plane} (hu : newW.G.Flow (List.ofFn newW.stub) u) :
    ∃ u', old.G.Flow (List.ofFn old.stub) u' ∧
      (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ totalArea u' = totalArea u := by
  cases h with
  | refl => exact ⟨_, hu, fun _ => rfl, rfl⟩
  | replace _ h₁ h₂ lift disk =>
    have h := hu
    rw [disk _ h]
    have hs := h.boundary_sum (List.nodup_ofFn.mpr newW.inj) (by simp [newW.fixed])
    classical
    obtain ⟨r⟩ := lift
    let f (d) := ∑ j, if old.stub j = d then u (newW.stub j) else 0
    have val (j) : f (old.stub j) = u (newW.stub j) := by simp [f,old.inj.eq_iff]
    let X d := (f d).1
    let Y d := (f d).2
    have same : (List.ofFn old.stub).map (pair X Y) = (List.ofFn newW.stub).map u := by
      rw [List.map_ofFn, List.map_ofFn]
      exact congrArg List.ofFn (funext val)
    rw [← same, list_sum_pair] at hs
    have hx := congrArg Prod.fst hs
    have hy := congrArg Prod.snd hs
    refine ⟨_, (r.flow X hx).pair (r.flow Y hy), ?_,
      (r.area_eq X Y hx hy).trans (congrArg area same)⟩
    intro j
    have mem : old.stub j ∈ List.ofFn old.stub := List.mem_ofFn.mpr ⟨j,rfl⟩
    exact (Prod.ext (r.agree X _ mem) (r.agree Y _ mem)).trans (val j)

theorem Subs.exists_iff {old newW : Window b k} (h : Subs old newW) (t : Fin b) :
    (∃ v, newW.terminal v = some t) ↔ (∃ v, old.terminal v = some t) := by
  cases h with
  | refl => rfl
  | replace _ h₁ h₂ => simp [h₁, h₂]

theorem Subs.unique {old newW : Window b k} (h : Subs old newW) {t : Fin b}
    (ht : ∀ v w, old.terminal v = some t → old.terminal w = some t → v = w) :
    ∀ v w, newW.terminal v = some t → newW.terminal w = some t → v = w := by
  cases h with
  | refl => exact ht
  | replace _ _ h₂ => simp [h₂]

end

variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)

def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ hinv

def terminals (v : Σ i, (W i).V) : Option (Fin b) :=
  (W v.1).terminal v.2

abbrev embedStub := Map.embedStub fun i => (W i).stub

theorem flip_stub (s : Σ i, Fin (k i)) :
    (glue W φ hinv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..

theorem flip_other (i : I) (d : Dart (W i).V) (hd : d ∉ Set.range (W i).stub) :
    (glue W φ hinv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ hd

theorem glue_preconn_iff :
    (glue W φ hinv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ (fun i => (W i).conn)

private theorem flow_iff (u : Dart (Σ i, (W i).V) → Plane) :
    (glue W φ hinv).Flow [] u ↔
    ((∀ i, (W i).G.Flow (List.ofFn (W i).stub)
      (u ∘ embedDart (V := fun i => (W i).V) i)) ∧
      ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  constructor
  · intro hu
    refine ⟨fun i => ⟨fun v => hu.sum ⟨i,v⟩,?_⟩,fun s => ?_⟩
    · intro d hd
      rw [Function.comp_apply, ← flip_other W φ hinv i d (by simpa using hd)]
      exact hu.neg _ (by simp)
    · rw [← flip_stub W φ hinv]
      exact hu.neg _ (by simp)
  · rintro ⟨h,e⟩
    refine ⟨fun v => (h v.1).sum _,?_⟩
    refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
    · intro s _
      rw [flip_stub]
      exact e s
    · intro i d hd _
      rw [flip_other W φ hinv i d hd]
      exact (h i).neg d (by simpa using hd)

/-- When the original peer was marked, its window stays unchanged. -/
private def target (i : I) (j : Fin (k i)) : Option (Fin b) × Port :=
  let s := φ ⟨i,j⟩
  let d := (W s.1).stub s.2
  ((W s.1).terminal d.1,d.2)

open scoped Classical in
private def peer {m : ℕ} (T : Window b m) (x : Fin m → Option (Fin b) × Port)
    (v : T.V) (p : Port) :=
  if h : (v,p) ∈ Set.range T.stub then x h.choose else (T.G.env T.terminal v).nbr p

private theorem peer_eq (i : I) (v : (W i).V) (p : Port) :
    ((glue W φ hinv).env (terminals W) ⟨i,v⟩).nbr p = peer (W i) (target W φ i) v p := by
  rw [Map.env_nbr,peer]
  change (terminals W ((glue W φ hinv).flip (embedDart i (v,p))).1,
    ((glue W φ hinv).flip (embedDart i (v,p))).2) = _
  split
  · next h =>
    conv_lhs => rw [←h.choose_spec]
    change (terminals W ((glue W φ hinv).flip (embedStub W ⟨i,h.choose⟩)).1,
      ((glue W φ hinv).flip (embedStub W ⟨i,h.choose⟩)).2) = _
    rw [flip_stub]
    rfl
  · next h => rw [flip_other W φ hinv i _ h]; rfl

private theorem peer_keep {m : ℕ} {A B : Window b m} (h : Subs A B)
    {x y : Fin m → Option (Fin b) × Port}
    (link : ∀ j i q, x j = (some i,q) → y j = (some i,q))
    (v : B.V) (i) (hv : B.terminal v = some i) :
    ∃ u, A.terminal u = some i ∧
      ∀ p j q, peer A x u p = (some j,q) → peer B y v p = (some j,q) := by
  cases h with
  | refl =>
    refine ⟨v,hv,fun p j q => ?_⟩
    unfold peer
    split
    · exact link _ _ _
    · exact id
  | replace _ _ none => simp [none] at hv

variable {W φ hinv}

private theorem path_keep {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i)) (ok : (glue W φ hinv).PathOK (terminals W)) :
    (glue W' φ hinv).PathOK (terminals W') := by
  have same {m : ℕ} {A B : Window b m} (z : Subs A B) (j i q)
      (e : (A.terminal (A.stub j).1,(A.stub j).2) = (some i,q)) :
      (B.terminal (B.stub j).1,(B.stub j).2) = (some i,q) := by
    cases z with
    | refl => exact e
    | replace _ old => simp [old] at e
  rintro ⟨a,v⟩ i hi
  obtain ⟨u,hu,pass⟩ := peer_keep (h a) (x:=target W φ a) (y:=target W' φ a)
      (fun j k p e => same (h _) _ k p e) v i hi
  have prev := ok ⟨a,u⟩ i hu
  simp only [peer_eq] at prev ⊢
  exact ⟨pass _ _ _ prev.1,fun j e => pass _ _ _ (prev.2.1 j e),
    fun j e => pass _ _ _ (prev.2.2 j e)⟩

/-- Simultaneously replacing windows preserves the panel condition. -/
theorem glue_subs [Finite I] {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i))
    (hp : (glue W φ hinv).Panel (terminals W)) :
    (glue W' φ hinv).Panel (terminals W') := by
  have each (t : Fin b) : ∃! v, terminals W' v = some t := by
    obtain ⟨⟨i,v⟩,hv,hu⟩ := hp.each t
    obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v,hv⟩
    refine ⟨⟨i,w⟩, hw, ?_⟩
    rintro ⟨j,y⟩ hy
    obtain ⟨x,hx⟩ := ((h j).exists_iff t).mp ⟨y,hy⟩
    have e : j = i := congrArg Sigma.fst (hu ⟨j,x⟩ hx)
    subst j
    congr 1
    exact (h i).unique (fun a b ha hb => by
      simpa using ((hu ⟨i,a⟩ ha).trans (hu ⟨i,b⟩ hb).symm)) y w hy hw
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp hp.preconn),
    each, path_keep h hp.path, ?_⟩
  intro u hu
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv u).mp hu
  choose v hadm hstub harea using fun i => (h i).pull (hlocal i)
  let y (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have same (s : Σ i, Fin (k i)) : y (embedStub W s) = u (embedStub W' s) := hstub s.1 s.2
  have hy := (flow_iff W φ hinv y).mpr ⟨hadm, by simpa only [same] using hwire⟩
  apply Eq.trans _ (hp.closed _ hy)
  let := Fintype.ofFinite I
  rw [totalArea_sigma, totalArea_sigma]
  exact Finset.sum_congr rfl (fun i _ => (harea i).symm)

end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
