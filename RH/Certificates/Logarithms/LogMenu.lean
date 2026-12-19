module
public import RH.Certificates.Elimination.LogSolve
public import Mathlib.Data.List.Dedup

/-! A maximum on the right gives a finite choice. A different choice
may win at every tolerance. Split only the finitely many choices in
the current request. -/
@[expose] public section
namespace ExactPrice
variable {X : Type*}

inductive Test (X : Type*) where
  | yes | no
  | atom (f : Lin X)
  | both (s t : Test X)
  | either (s t : Test X)

namespace Test

def holds (δ : ℝ) (x : X → ℝ) : Test X → Prop
  | .yes => True
  | .no => False
  | .atom f => f.eval x ≤ δ
  | .both s t => s.holds δ x ∧ t.holds δ x
  | .either s t => s.holds δ x ∨ t.holds δ x

def casesOf : Test X → List (List (Lin X))
  | .yes => [[]]
  | .no => []
  | .atom f => [[f]]
  | .both s t => s.casesOf.flatMap fun a => t.casesOf.map fun b => a ++ b
  | .either s t => s.casesOf ++ t.casesOf

def pass (a : List (Lin X)) (δ : ℝ) (x : X → ℝ) := ∀ f ∈ a, f.eval x ≤ δ

theorem pass_append (a b : List (Lin X)) (δ : ℝ) (x : X → ℝ) :
    pass (a ++ b) δ x ↔ pass a δ x ∧ pass b δ x := by
  simp only [pass,List.forall_mem_append]

theorem unroll (t : Test X) (δ : ℝ) (x : X → ℝ) :
    t.holds δ x ↔ ∃ a ∈ t.casesOf, pass a δ x := by
  induction t with
  | yes | no | atom => simp [holds,casesOf,pass]
  | either s t hs ht =>
    simp only [holds,casesOf,List.mem_append,hs,ht]
    grind
  | both s t hs ht =>
    rw [holds,casesOf,hs,ht]
    constructor
    · rintro ⟨⟨a,ha,pa⟩,b,hb,pb⟩
      exact ⟨a++b,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,
        (pass_append ..).mpr ⟨pa,pb⟩⟩
    · rintro ⟨c,hc,p⟩
      obtain ⟨a,ha,q⟩ := List.mem_flatMap.mp hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp q
      obtain ⟨pa,pb⟩ := (pass_append ..).mp p
      exact ⟨⟨a,ha,pa⟩,b,hb,pb⟩

theorem fixed_case (l : List (List (Lin X)))
    (h : ∀ δ : ℝ, 0 < δ → ∃ a ∈ l, ∃ x, pass a δ x) :
    ∃ a ∈ l, ∀ δ : ℝ, 0 < δ → ∃ x, pass a δ x := by
  induction l with
  | nil => simpa using h 1 one_pos
  | cons a l ih =>
    by_cases win : ∀ δ : ℝ, 0 < δ → ∃ x, pass a δ x
    · exact ⟨a,List.mem_cons_self,win⟩
    push Not at win
    obtain ⟨b,pos,bad⟩ := win
    have use : ∀ δ : ℝ, 0 < δ → ∃ a ∈ l, ∃ x, pass a δ x := by
      intro δ hd
      obtain ⟨s,hs,x,hx⟩ := h (min b δ) (lt_min pos hd)
      rcases List.mem_cons.mp hs with rfl|mem
      · exact False.elim (bad x fun f hf => (hx f hf).trans (min_le_left _ _))
      · exact ⟨s,mem,x,fun f hf => (hx f hf).trans (min_le_right _ _)⟩
    obtain ⟨u,hu,ok⟩ := ih use
    exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩

variable [DecidableEq X]

def keys (a : List (Lin X)) : List X := (a.flatMap Lin.vars).dedup

theorem near_case (a : List (Lin X)) (h : ∀ δ : ℝ, 0 < δ → ∃ x, pass a δ x) :
    Near (keys a) (a.map Cut.mono) := by
  intro δ hd
  obtain ⟨x,p⟩ := h δ hd
  let y (i : X) := if i ∈ keys a then x i else 0
  refine ⟨y,fun i hi => ite_eq_right hi,?_⟩
  intro b hb
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
  have eq : f.eval y = f.eval x := by
    apply Lin.congr
    intro i hi
    exact ite_eq_left (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨f,hf,hi⟩))
  simpa only [Cut.score,Cut.mono,eq,Rat.cast_one,one_mul,sub_nonpos] using p f hf

def search : List (List (Lin X)) → Option (X → Amount)
  | [] => none
  | a::l => match solve (keys a) (a.map Cut.mono) with
    | some u => some u.get
    | none => search l

theorem search_ok (l : List (List (Lin X))) {u : X → Amount} (ok : search l = some u) :
    ∃ a ∈ l, pass a 0 (read u) := by
  induction l with
  | nil => cases ok
  | cons a l ih =>
    rw [search] at ok
    split at ok
    · cases ok
      have yes := sound ‹solve _ _ = some _›
      refine ⟨a,List.mem_cons_self,fun f hf => ?_⟩
      simpa [Cut.score,Cut.mono] using yes (Cut.mono f) (List.mem_map_of_mem hf)
    · obtain ⟨b,hb,p⟩ := ih ok
      exact ⟨b,List.mem_cons_of_mem _ hb,p⟩

theorem search_finds (l : List (List (Lin X))) (a : List (Lin X)) (ha : a ∈ l)
    (h : Near (keys a) (a.map Cut.mono)) : ∃ u, search l = some u := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [search]
    split
    · exact ⟨_,rfl⟩
    · rcases List.mem_cons.mp ha with rfl|m
      · obtain ⟨u,hu⟩ := complete h
        simp_all
      · exact ih m

def run (t : Test X) := search t.casesOf

theorem finds (t : Test X) (h : ∀ δ : ℝ, 0 < δ → ∃ x, t.holds δ x) :
    ∃ u, t.run = some u ∧ t.holds 0 (read u) := by
  obtain ⟨a,ha,p⟩ := fixed_case t.casesOf (by
    intro δ hd
    obtain ⟨x,q⟩ := h δ hd
    obtain ⟨b,hb,hx⟩ := (unroll ..).mp q
    exact ⟨b,hb,x,hx⟩)
  obtain ⟨u,hu⟩ := search_finds _ a ha (near_case _ p)
  exact ⟨u,hu,(unroll ..).mpr (search_ok _ hu)⟩

end Test
end ExactPrice
