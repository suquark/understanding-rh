-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Phase.Defs
public import RH.Coefficients.Bose.Basic
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R L X Y : Type} [CommRing R] {T : Bose R L X} {U : Bose R L Y}
    {x : Signal R L X} {p n : ℕ} {f : PL}

/-- Order zero records an ordinary read. It gives any positive order
with the zero representative. A positive order alone cannot be used
as an ordinary read. -/
lemma Tag.plain (hx : Tag T p 0 x f) : Net.Soft T x f := by
  have extract {x : Signal R L X} {f : PL} {n : ℕ} (hh : Tag T p n x f) (e : n = 0) : Net.Soft T x f := by
    unfold Tag at hh
    induction hh with
    | read h => exact h
    | two => omega
    | add _ _ ix iy => exact (ix e).add (iy e)
    | sup _ _ ix iy => exact (ix e).sup (iy e)
    | mono _ h ix => exact (ix e).mono h
    | smul _ r ix => exact (ix e).smul r
    | mul_profile _ hy k ix => exact (ix e).mul hy k
    | joint _ _ _ zy cap _ ix _ => exact (ix (by omega)).mul zy cap
  exact extract hx rfl

lemma Tag.lower (hx : Tag T p n x f) {m : ℕ} (hm : 0 < m) (h : m ≤ n) : Tag T p m x f := by
  unfold Tag at *
  induction hx generalizing m with
  | read hx => exact .read hx
  | two s hs =>
    obtain rfl : m = 1 := le_antisymm h hm
    exact .two s hs
  | add _ _ ix iy => exact .add (ix hm h) (iy hm h)
  | sup _ _ ix iy => exact .sup (ix hm h) (iy hm h)
  | mono _ he ix => exact .mono (ix hm h) he
  | smul _ _ ix => exact .smul (ix hm h) _
  | mul_profile _ hy k ix => exact .mul_profile (ix hm h) hy k
  | @joint a b x y f g w k r _ _ wx zy cap split ix iy =>
    by_cases le : m ≤ a
    · exact .mul_profile (ix hm le) zy cap
    by_cases az : a = 0
    · rw [mul_comm]
      exact .mul_profile (iy hm (by omega)) wx (fun P Q => by
        rw [add_comm,add_comm (g P)]; exact split Q P)
    rw [← Nat.add_sub_of_le (by omega : a ≤ m)]
    exact .joint (ix (by omega) le_rfl) (iy (by omega) (by omega)) wx zy cap split

lemma Embeds.tag {e : X → Y} (h : T.Embeds U e) (hx : Tag T p n x f) :
    Tag U p n (Signal.rename e x) f := by
  unfold Tag at *
  induction hx with
  | read hx => exact .read (hx.rename h)
  | two s _ =>
    rw [Signal.rename_C]
    exact Tag.two (h.taps s.hu) (h.taps s.hv) (by rw [← map_add,←s.eq,Signal.rename_C])
      s.h s.neg s.pos
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ he ix => exact .mono ix he
  | smul _ _ ix => rw [map_smul]; exact .smul ix _
  | mul_profile _ hy k ix => rw [map_mul]; exact .mul_profile ix (hy.rename h) k
  | joint _ _ wx zy cap split ix iy =>
    rw [map_mul]
    exact .joint ix iy (wx.rename h) (zy.rename h) cap split

lemma Tag.zero : Tag T p n 0 f := Tag.read (.zero f)
lemma Tag.neg (hx : Tag T p n x f) : Tag T p n (-x) f := by simpa using hx.smul (-1:R)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
