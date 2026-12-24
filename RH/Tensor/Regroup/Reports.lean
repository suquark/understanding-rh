module
public import RH.Tensor.Regroup.Tiles
public import RH.Tensor.Regroup.Sites
public import RH.Tensor.Regroup.Headers

/-! The two ends of a cut transmit just the original tile and port
together with the names and loads at each separator step. An unused
slot repeats the local data, so that an absent wire has one encoding. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
open scoped Classical
set_option exponentiation.threshold 5000
variable {s : Scale} {B : RingHost.Bus s}

abbrev Full (s : Scale) := RingHost.Site s × Fin (pad s)
abbrev Key (s : Scale) := Full s × Option (Fin (localSize s))
abbrev Times (s : Scale) := Fin (count s+1)
abbrev Track (s : Scale) := Times s → RingHost.Site s
abbrev Load (s : Scale) := Fin (count s) → Fin (rate s * (4*localSize s) + localSize s + 1)
abbrev History (s : Scale) := Separator.RankSep.History (localSize s) (count s) (rate s)
abbrev Token (B : RingHost.Bus s) := Dart B.kit.R × (Times s → Full s) × Load s
abbrev Ask (s : Scale) := PublicLabels.Req (Full s) (RingHost.Site s) (cap s)
abbrev Display (B : RingHost.Bus s) :=
  Letter B × Rank s × Track s × (Port → Track s) × (Port → Dart B.kit.R) × Bool × s.Pin

def fullName (p : RingHost.Site s) (i : Fin (localSize s)) : Full s :=
  (p,(finProdFinEquiv.symm i).2)
def fullPath (p : Track s) (h : History s) (i : Times s) := fullName (p i) (h.1 i)

def Physical (p : RingHost.Site s) (a : Dart B.kit.R) (q : RingHost.Site s) (b : Dart B.kit.R) : Prop :=
  (B.Internal a b ∧ q = p) ∨ ∃ i, B.Bridge a b i ∧ q = RingHost.near s p i

def Alphabet.incoming (a : Alphabet B) (i : Port) : History s :=
  match a.note.2 i with
  | .inr h => h
  | .inl _ => RankSep.history (rate s) a.current

namespace Display
variable (u : Display B)
def letter := u.1
def row := u.letter.row
def stations := u.2.1
def own := u.2.2.1
def other := u.2.2.2.1
def peer := u.2.2.2.2.1
def bit := u.2.2.2.2.2.1
def pin := u.2.2.2.2.2.2
def site := u.own 0
def record : B.Record := ((u.site,u.bit,u.pin),u.row.tile)
def selfPath := RankSep.history (rate s) u.row.current
def ownName := fullPath u.own u.selfPath
def part := u.ownName (Fin.last (count s))

def bad : Bool := Sum.elim (fun _ => false) (fun _ => true) u.letter
def key : Key s :=
  (u.part, if u.bad ∧ u.row.root = none then some u.row.name else none)

def root : Bool := u.bad || u.row.root.isSome

def here (i : Port) : Token B := ((u.row.tile,i),u.ownName,u.selfPath.2)
def there (i : Port) : Token B :=
  (u.peer i,fullPath (u.other i) (u.row.incoming i),(u.row.incoming i).2)

def claim (p : RingHost.Site s) (i : Fin (localSize s)) :=
  (u.part,u.stations,(finProdFinEquiv.symm i).1,p)

def requests : Multiset (Ask s) :=
  {Sum.inr (u.claim u.site u.row.name,u.row.file)} +
  Multiset.tab (fun j => Sum.inl (u.claim (u.own j) (u.selfPath.1 j))) +
  Multiset.tab (fun i : Port × Times s =>
    Sum.inl (u.claim (u.other i.1 i.2) ((u.row.incoming i.1).1 i.2)))

/-- The cut test, the header test and the public row types use the
same centre. No bit is guessed for an unmarked record. -/
structure Printed : Prop where
  shown : u.bad ∨ u.row.visible
  blank : B.marked u.row.tile ≠ true → u.bit = false ∧ u.pin = (0,false)
  unused : ∀ i, ¬u.row.crosses i → u.other i = u.own ∧ u.peer i = (u.row.tile,i)
  used : ∀ i, u.row.crosses i →
    Physical (B:=B) u.site (u.row.tile,i) (u.other i 0) (u.peer i) ∧
      (u.there i).2.1 (Fin.last (count s)) ≠ u.part

def head := PublicHead.head B u.record
def need := PublicHead.need B u.record

end Display

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Params
local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s}

def badAt (m : Multiset (Display B)) (κ : Full s) :=
  (Jobs.fiber Display.part m κ).filterMap (fun u => badLetter (some u.letter))

def showAt (m : Multiset (Display B)) (k : Key s) : Multiset (Label B) :=
  (Jobs.fiber Display.key m k).map (fun u => some u.letter)

def printedShift (m : Multiset (Display B)) : ℤ :=
  ((m.filterMap Display.head).map PublicHead.shift).sum

/-- All tests on the exterior. No assignment of internal tiles is
required for any of these checks. -/
structure Public (x : s.Input) (m : Multiset (Display B)) : Prop where
  printed : ∀ u ∈ m, u.Printed
  short : m.card ≤ terminals posts s
  main : ∀ κ ∈ m.map Display.part, (κ,none) ∈ m.map Display.key
  roots : ∀ k ∈ m.map Display.key,
    ((Jobs.fiber Display.key m k).filter (fun u => u.root = true)).card = 1
  ranks : PublicLabels.Honest (RingHost.near s) (m.bind Display.requests)
  heads : PublicHead.Checked x (m.filterMap Display.head) (m.filterMap Display.need)
  cuts : InBal (m.bind (fun u => Multiset.tab (fun i => (u.here i,u.there i))))
  bal : ∀ κ, Bal Env.sock (badAt m κ)

abbrev Posted (B : RingHost.Bus s) := {m : Multiset (Display B) // ∃ x, Public x m}
abbrev Index (m : Multiset (Display B)) := {k : Key s // k ∈ m.map Display.key}

/-- Compilation introduces one auxiliary row per station in each dictionary.
The multiset of these rows is uniquely determined by the displayed rows. -/
structure PublicCompiler (B : RingHost.Bus s) where
  A : Register s
  valid : A.Valid
  fast : A.Format
  letters : Label B ≃ A.Y
  rows : A.Proposal ≃ Posted B
  keys : ∀ e, A.Keys e ≃ Index (rows e).val
  check : ∀ x e, A.data.Valid x e.val ↔ Public x (rows e).val
  shift : ∀ e, A.data.exponent e.val = printedShift (rows e).val
  shown : ∀ e k, A.display e.val k.val =
    (showAt (rows e).val (keys e k).val).map letters

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
