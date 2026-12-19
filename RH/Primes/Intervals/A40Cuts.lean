import RH.Primes.Grid.ClassInputs

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
open Finset NumberField

abbrev Table := Finset (ℚ × ℚ)

def liftPair (i : ℚ × ℚ) : ℝ × ℝ := (i.1,i.2)

def Prints (D : Table) (A : Band) : Prop :=
  A.intervals = D.image liftPair

def limit (D : Table) (l : ℚ) : ℕ := D.sup fun i => ⌊i.2/l⌋₊

def marks (D : Table) (l u : ℚ) : Finset ℚ :=
  insert l (insert u (D.biUnion fun i => (ShiftTable.candidates (limit D l)).biUnion
    fun p => {i.1/p.val,i.2/p.val}))

def nextMid (E : Finset ℚ) (a : ℚ) : ℚ :=
  if h : (E.filter (a < ·)).Nonempty then
    (a + (E.filter (a < ·)).min' h)/2
  else a

def samples (D : Table) (l u : ℚ) : Finset ℚ :=
  let E := marks D l u
  (E.filter fun a => l ≤ a ∧ a < u).image (nextMid E)

variable {D A B : Table} {E : Finset ℚ} {l u : ℚ} {x : ℝ}

lemma position (hy : x ∈ Set.Icc (l:ℝ) u) (lt : l < u)
    (hl : l ∈ E) (hu : u ∈ E) :
    ∃ a b : ℚ, a ∈ E ∧ l ≤ a ∧ a < u ∧ b ≤ u ∧ a < b ∧
      nextMid E a = (a+b)/2 ∧ (a:ℝ) ≤ x ∧ x ≤ b ∧
        ∀ c ∈ E, c ≤ a ∨ b ≤ c := by
  have hn : (E.filter fun a : ℚ => (a:ℝ) ≤ x ∧ a < u).Nonempty :=
    ⟨l, mem_filter.mpr ⟨hl,hy.1,lt⟩⟩
  let a := (E.filter fun a : ℚ => (a:ℝ) ≤ x ∧ a < u).max' hn
  obtain ⟨ha,hax,hau⟩ := mem_filter.mp (max'_mem _ hn)
  have hla : l ≤ a := le_max' _ _ (mem_filter.mpr ⟨hl,hy.1,lt⟩)
  have hn' : (E.filter (a < ·)).Nonempty := ⟨u,mem_filter.mpr ⟨hu,hau⟩⟩
  let b := (E.filter (a < ·)).min' hn'
  obtain ⟨hb,hab⟩ := mem_filter.mp (min'_mem _ hn')
  have hbu : b ≤ u := min'_le _ _ (mem_filter.mpr ⟨hu,hau⟩)
  refine ⟨a,b,ha,hla,hau,hbu,hab,dite_eq_left hn',hax,?_,?_⟩
  · by_contra! h
    have hlt : b < u := by exact_mod_cast h.trans_le hy.2
    exact hab.not_ge (le_max' _ _ (mem_filter.mpr ⟨hb,h.le,hlt⟩))
  intro c hc
  exact or_iff_not_imp_left.mpr fun h =>
    min'_le _ _ (mem_filter.mpr ⟨hc,lt_of_not_ge h⟩)

lemma samples_range (hy : x ∈ Set.Icc (l:ℝ) u) (lt : l < u) (D : Table) :
    ∃ y ∈ samples D l u, ∀ c ∈ marks D l u,
      (c ≤ y → (c:ℝ) ≤ x) ∧ (y ≤ c → x ≤ c) := by
  obtain ⟨a,b,ha,hla,hau,hbu,hab,eq,lx,xu,h⟩ :=
    position (E:=marks D l u) hy lt (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
  refine ⟨_, mem_image_of_mem (nextMid (marks D l u)) (mem_filter.mpr ⟨ha,hla,hau⟩), ?_⟩
  intro c hc
  rw [eq]
  rcases h c hc with hh|hh
  · exact ⟨fun _ => (Rat.cast_le.mpr hh).trans lx, fun he => by linarith⟩
  · exact ⟨fun he => by linarith, fun _ => xu.trans (Rat.cast_le.mpr hh)⟩

lemma samples_mem {y : ℚ} (hy : y ∈ samples D l u) : l ≤ y ∧ y ≤ u := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨_,hla,hau⟩ := mem_filter.mp ha
  have hm : u ∈ (marks D l u).filter (a < ·) :=
    mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self ..),hau⟩
  have hn : ((marks D l u).filter (a < ·)).Nonempty := ⟨u,hm⟩
  have h₁ := min'_le _ _ hm
  have h₂ := (mem_filter.mp (min'_mem _ hn)).2
  rw [nextMid,dite_eq_left hn]
  constructor <;> linarith

/-- Enumerate just the primes meeting one of the closed intervals. -/
def hits (D : Table) (Y : ℕ) (y : ℚ) :=
  (ShiftTable.candidates Y).filter fun p =>
      ∃ i ∈ D, i.1 / p.val ≤ y ∧ y ≤ i.2 / p.val

lemma hits_sub {y : ℚ}
    (hy : ∀ c ∈ marks D l u, (c ≤ y → (c:ℝ) ≤ x) ∧ (y ≤ c → x ≤ c))
    {H : Band} (hA : A ⊆ D) (print : Prints A H) :
    hits A (limit D l) y ⊆ H.primes x := by
  classical
  intro p hp
  obtain ⟨hc,i,hi,hl,hu⟩ := mem_filter.mp hp
  have incl : ({i.1 / p.val,i.2 / p.val} : Finset ℚ) ⊆ marks D l u := by
    intro t ht
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_biUnion.mpr ⟨i,hA hi,mem_biUnion.mpr ⟨p,hc,ht⟩⟩))
  refine H.mem_primes.mpr (H.interval_subset
    (show liftPair i ∈ H.intervals from print.symm ▸ mem_image_of_mem _ hi) ?_)
  have pos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have ha := (hy _ (incl (mem_insert_self ..))).1 hl
  have hb := (hy _ (incl (mem_insert_of_mem (mem_singleton_self _)))).2 hu
  push_cast at ha hb
  exact ⟨(div_le_iff₀ pos).mp ha,(le_div_iff₀ pos).mp hb⟩

lemma primes_sub {y : ℚ} (hl : 0 < l) (hly : l ≤ y)
    {H : Band} (hA : A ⊆ D) (print : Prints A H) :
    H.primes y ⊆ hits A (limit D l) y := by
  intro p hin
  obtain ⟨i,hi,hx⟩ := H.mem_carrier.mp (H.mem_primes.mp hin)
  rw [print] at hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  have h : a.1 ≤ y*p.val ∧ y*p.val ≤ a.2 := by
    change (a.1:ℝ) ≤ (y:ℝ)*p.val ∧ (y:ℝ)*p.val ≤ a.2 at hx
    exact_mod_cast hx
  have hpos : 0 < (p.val:ℚ) := by exact_mod_cast p.property.pos
  refine mem_filter.mpr ⟨ShiftTable.mem_candidates.mpr ?_,
    a,ha,(div_le_iff₀ hpos).mpr h.1,(le_div_iff₀ hpos).mpr h.2⟩
  have hlim : ⌊a.2/l⌋₊ ≤ limit D l := le_sup (f:=fun i => ⌊i.2/l⌋₊) (hA ha)
  exact le_trans (Nat.le_floor ((le_div_iff₀' hl).mpr
    ((mul_le_mul_of_nonneg_right hly hpos.le).trans h.2))) hlim

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
