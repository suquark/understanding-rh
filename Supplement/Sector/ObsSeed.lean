import Supplement.Sector.ObsGrid

/-! The seed contains the word and permutation, two families of packets,
extra words for the omitted ranks and a mask for each rank. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget UniformDigits

namespace TicketInput.RationalView
open Placed BinaryCompute

variable (v : Params) (n : ℕ)

def wordSites : Finset Grid :=
  {0,(firstRadius v:ℚ)^6000 • vec 0 1}

def controller : Finset Grid :=
  let A := (firstRadius v:ℚ)^6000
  {0,vec (-3*A) 0,vec (3*A) 0,vec 0 (-4*A)}

lemma wordSites_eq : realSites (wordSites v) =
    BinaryInitial.wordSites (controllerHeight v) := by
  simp only [wordSites,real_insert,real_singleton,site_zero,site_smul,site_vec,
    BinaryInitial.wordSites,Reflection.Mirror.tip,controllerHeight]
  push_cast
  rfl

lemma controller_eq : realSites (controller v) =
    BinaryInitial.controller (controllerHeight v) := by
  simp only [controller,real_insert,real_singleton,site_zero,site_vec,BinaryInitial.controller,controllerHeight]
  push_cast
  rfl

local instance fieldCode (d : ℕ) [NeZero d] : Encodable (ZMod d) :=
  Encodable.ofEquiv (Fin d) (ZMod.finEquiv _).toEquiv.symm

def origin : Placed (Core n) :=
  (copies (wordSites v) Prod.fst).both
    (copies (controller v) (fun z : Core n => fun j => z.2 j))

lemma origin_eq : (origin v n).Names (BinaryView.origin v n) := by
  have h : (copies (controller v) (fun z : Core n => fun j => z.2 j)).Names
      (View.copies (BinaryInitial.controller (controllerHeight v)) Prod.snd) := by
    intro u x y
    rw [← names_copies (controller_eq v) (fun z : Core n => fun j => z.2 j) u x y]
    exact ⟨fun a t => congrArg (fun z : Equiv.Perm (Fin n) => fun j => z j) (a t),
      fun a t => Equiv.ext (congrFun (a t))⟩
  exact (names_copies (wordSites_eq v) Prod.fst).both h

variable {I : Type}

def appendFan (p : Placed I) (x : I → Word n) : Placed (I × Front v n) :=
  (p.pull Prod.fst).both (collect fun i : Rank v =>
    copies (points v i) (fun z : I × Front v n => fun l => leaves (x z.1 l) (z.2 l) i))

lemma appendFan_eq {p : Placed I} {V : View Plane I} (h : p.Names V) (x : I → Word n) :
    (appendFan v n p x).Names (BinaryView.appendFan v n V x) :=
  (h.pull Prod.fst).both (names_collect fun i : Rank v =>
    names_copies (points_eq v i) (fun z : I × Front v n => fun l => leaves (x z.1 l) (z.2 l) i))

def before : Placed (BinaryView.Before v n) :=
  ((appendFan v n (appendFan v n (origin v n) first) (second v n)).pull
    (BinaryView.ordered v n)).both
      (collect fun j => single (vec 1 0) (BinaryView.missingWord v n j))

lemma before_eq : (before v n).Names (BinaryView.before v n) :=
  ((appendFan_eq v n (appendFan_eq v n (origin_eq v n) first) (second v n)).pull
    (BinaryView.ordered v n)).both
      (names_collect fun j => names_single site_axis (BinaryView.missingWord v n j))

def maskSites (i : Rank v) : Finset Grid :=
  insert ((32*(v.m:ℚ)-(v.m:ℚ)^10) • vec 1 0) (points v i)

lemma maskSites_eq (i : Rank v) :
    realSites (maskSites v i) = BinaryChoice.points v {BinaryView.leftSite v} i := by
  rw [maskSites,real_insert,site_smul,site_axis,points_eq,BinaryView.leftSite]
  push_cast
  ext p
  simp [BinaryChoice.points,BinaryInitial.path]

def seed : Placed (Seed v n) :=
  ((before v n).pull Prod.fst).both (collect fun i : Rank v =>
    copies (maskSites v i) (fun z : Seed v n => z.mask i))

lemma seed_eq : (seed v n).Names (BinaryView.seed v n) :=
  ((before_eq v n).pull Prod.fst).both (names_collect fun i : Rank v =>
    names_copies (maskSites_eq v i) (fun z : Seed v n => z.mask i))

end TicketInput.RationalView
