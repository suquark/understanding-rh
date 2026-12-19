module
public import RH.Prices.Planar.ProjectedCut
public import RH.Prices.Interpolate.Corners
public import RH.Tensor.Crossing.Growth

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Filter ShortFit Unfixed
open scoped Classical
noncomputable section
namespace FiniteRoutes
variable {K S : Type} [Field K] {F : Filter (Row K S)}

def cost (d : Distance S) (x y z w p q : S) (t u v : ℝ) :=
  t * (d x p + d y q) + u * (d z p + d w q) + v * d p q

variable (law : Sheet F id)
include law

/-- The one-bit error suffices. No exact logarithmic value is assumed. -/
lemma edge_bounds (i j : S) (U : Type) [Finite U] [Nonempty U] :
    ∀ᶠ p in F, (bits U-1)*distTable p i j ≤ edge i j U p ∧
      edge i j U p ≤ (bits U+1)*distTable p i j := by
  let g : Bool → S := fun b => if b then j else i
  let y := (Raw.label K g U).obj
  let z := (Raw.label K g (Fin 2)).obj
  let m := ⌊bits U⌋₊
  have lo : (m:ℝ) ≤ bits U := Nat.floor_le (bits_nonneg _)
  have hi : bits U ≤ m+1 := (Nat.lt_floor_add_one _).le
  have first : y.Res (z^m) := by
    unfold y z
    rw [Raw.label_pow]
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two] using lo
  have second : (z^(m+1)).Res y := by
    unfold y z
    rw [Raw.label_pow]
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two] using hi
  filter_upwards [law.nonneg z,law.res first,law.res second,law.pow z m,law.pow z (m+1)]
    with p nn left right a b
  simp only [id_eq] at nn left right a b
  rw [a] at left
  rw [b,Nat.cast_succ] at right
  simp only [edge,distTable,Raw.edge_label]
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hi) nn).trans left,
    right.trans (mul_le_mul_of_nonneg_right (add_le_add_left lo _) nn)⟩

lemma pay (x y z w p q : S) (X Y R : Type) [Finite X] [Finite Y] [Finite R]
    [Nonempty X] [Nonempty Y] [Nonempty R] {a b c L : ℝ} (hL : 1 ≤ L)
    (hX : bits X ≤ (a+1)*L) (hY : bits Y ≤ (b+1)*L) (hR : bits R ≤ (c+1)*L) :
    ∀ᶠ s in F, edge x p X s + edge z p Y s + (edge y q X s + edge w q Y s + edge p q R s) ≤
      cost (distTable s) x y z w p q (a+2) (b+2) (c+2) * L := by
  have upper (i j : S) (U : Type) [Finite U] [Nonempty U] {r : ℝ}
      (h : bits U ≤ (r+1)*L) :
      ∀ᶠ s in F, edge i j U s ≤ (r+2)*L*distTable s i j := by
    filter_upwards [edge_bounds law i j U,law.nonneg (Raw.edge K i j (Fin 2)).obj]
      with s k nn
    exact k.2.trans (mul_le_mul_of_nonneg_right (by linarith only [h,hL]) nn)
  filter_upwards [upper x p X hX,upper z p Y hY,upper y q X hX,upper w q Y hY,upper p q R hR]
    with s a1 b1 a2 b2 e
  unfold cost
  linarith only [a1,b1,a2,b2,e]

lemma receive (i j : S) (U : Type) [Finite U] [Nonempty U] {a L : ℝ}
    (hL : 1 ≤ L) (h : a*L ≤ bits U) :
    ∀ᶠ s in F, (a-1)*distTable s i j * L ≤ edge i j U s := by
  filter_upwards [edge_bounds law i j U,law.nonneg (Raw.edge K i j (Fin 2)).obj] with s k nn
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith only [h,hL]) nn).trans k.1

/-- A fixed list of four dimensions gives one inequality on every
applicable row, with one extra bit in each input and two in each output. -/
theorem integer_bound [Fintype S] (x y z w p q m n : S) (a b c e : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (size : 2*(a^2+b^2) ≤ c^2+e^2) :
    ∀ᶠ s in F, ((a:ℝ)-1)*distTable s x y + ((b:ℝ)-1)*distTable s z w ≤
      max (cost (distTable s) x y z w p q (a+2) (b+2) (c+2))
        (cost (distTable s) x y w z m n (a+2) (b+2) (e+2)) + sumCost K S s := by
  have sizes := finite_dimensions a b c e ha hb hc he size
  generalize cutoffs a b c e = cuts at sizes
  obtain ⟨H,E,T,U⟩ := cuts
  obtain ⟨L,hL,hsize,hl,el,hu,eu,tu,uu⟩ := sizes
  have state (B : ℕ) : Nonempty ↥(states B) := ⟨⟨0,by simp⟩⟩
  have := state H
  have := state E
  have := state T
  have := state U
  have pop (B : ℕ) : bits ↥(states B) = Real.logb 2 (population B) := by
    rw [bits_eq,Fintype.card_coe];rfl
  have chan (B : ℕ) : bits (Crossing.Channel B) = Real.logb 2 (population B * (B+1) : ℕ) := by
    rw [bits_eq,Crossing.card_channel]
  rw [← pop H] at hl hu
  rw [← pop E] at el eu
  rw [← chan T] at tu
  rw [← chan U] at uu
  filter_upwards [receive law x y ↥(states H) hL hl,receive law z w ↥(states E) hL el,
    shifted_bound law x y z w p q m n H E T U hsize,
    pay law x y z w p q _ _ _ hL hu eu tu,pay law x y w z m n _ _ _ hL hu eu uu,
    law.nonneg (Raw.label K (id : S → S) Bool).obj] with s a1 b1 c1 p1 q1 nz
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one hL)
  rw [add_mul,add_mul (max _ _),max_mul_of_nonneg _ _ (zero_le_one.trans hL)]
  exact (add_le_add a1 b1).trans (c1.trans (add_le_add (max_le_max p1 q1)
    (le_mul_of_one_le_right nz hL)))

end FiniteRoutes
