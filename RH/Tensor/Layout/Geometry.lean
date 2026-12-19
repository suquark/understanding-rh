module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Layout.Defs

/-!
# Width geometry for the polygon argument

We use cap steps (adapt the Euclidean tensor references, in particular
Spectral Books). At such a step we add one point `c` to a finite set,
optionally throw away some points, and achieve a width increment
exactly that for a single triangle over a pair `a,b`.

Here: to add a new point of maximal norm we can always do this,
in a controlled number of steps. Argue by a supporting line through
the new point; move along that line from first contact with the
existing hull to the new point, tracking which off-line neighbor works.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open ArcCost Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

variable {s : Finset Plane}

lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

lemma planar (s : Finset Plane) : Has (support s) (width s) := by
  have h : Pieces (support s) := by
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
        using Pieces.const 0
    induction hs using Finset.Nonempty.cons_induction with
    | singleton x =>
      rw [funext (support_one x)]; exact Pieces.line _
    | cons x s h hs ih =>
      rw [Finset.cons_eq_insert, funext (ins hs x)]
      exact (Pieces.line _).sup ih
  exact h.admits.has

@[simp] lemma empty_width : width ∅ = 0 := by
  apply (planar _).unique
  rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
  exact Has.zero

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let S : Finset Plane := {a,b,c}
  have eq (g : Plane) : support S g + support S (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [S, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have absProj (v : Plane) : Has (fun x => |⟪v,x⟫|) (2*‖v‖) := by
    have h := (unit_projection v).add (unit_projection (-v))
    have i (x : ℝ) : max x 0 + max (-x) 0 = |x| := by rw [abs_eq_max_neg];grind
    simpa only [norm_neg,inner_neg_left,i,two_mul] using h
  have h := (((absProj (a-b)).add (absProj (b-c))).add (absProj (c-a))).scale (1/2)
  have e := (planar S).add (planar S).antipode
  simp_rw [eq,div_eq_inv_mul] at e
  simp only [one_div] at h
  have k := e.unique h
  change width S = _
  rw [perim3,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  linarith only [k]

lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b

/-! ### Cap construction -/

/-- Coordinates adapted to an outside point and a supporting tangent.
The tangent axis runs from first contact towards the outside point
as parameter goes from left to right. -/
structure Frame (s : Finset Plane) where
  h : Plane → ℝ
  y : Plane → ℝ
  repr (g : Plane) : ∃ r q k : ℝ, ∀ v : Plane, ⟪v, g⟫ = r * h v + q * y v + k
  x : ℝ → Plane
  hx (t) : h (x t) = t
  yx (t) : y (x t) = 0
  start : ℝ
  contact : x start ∈ s
  above (v) : v ∈ s → 0 ≤ y v
  nearest (v) : v ∈ s → y v = 0 → h v ≤ start

def orth (z : Plane) : Plane := !₂[-(z 1), z 0]

lemma projection (v g z : Plane) :
    ⟪v, g⟫ * ‖z‖^2 = ⟪z, g⟫ * ⟪v, z⟫ + ⟪orth z, g⟫ * ⟪v, orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, orth, Fin.sum_univ_two, Real.inner_apply]
  simp
  ring

/-- Both coordinates stay in a prescribed real subfield. This controls
the locations read by the cap steps, but imposes no condition on widths. -/
def Located (F : Subfield ℝ) (x : Plane) : Prop := ∀ i, x i ∈ F

lemma Located.inner {F : Subfield ℝ} {x y : Plane}
    (hx : Located F x) (hy : Located F y) : ⟪x,y⟫ ∈ F := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  exact F.add_mem (F.mul_mem (hx 0) (hy 0)) (F.mul_mem (hx 1) (hy 1))

structure Frame.DefinedOver (k : Frame s) (F : Subfield ℝ) : Prop where
  start : k.start ∈ F
  height : ∀ v ∈ s, k.h v ∈ F
  side : ∀ v ∈ s, k.y v ∈ F
  point : ∀ t ∈ F, Located F (k.x t)

lemma frame {z : Plane} (hs : s.Nonempty) (hz : z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) {F : Subfield ℝ}
    (ss : ∀ x ∈ s, Located F x) (sz : Located F z) :
    ∃ k : Frame s, k.start < 0 ∧ k.x 0 = z ∧ k.DefinedOver F := by
  let h (v : Plane) := ⟪v-z, z⟫
  let j (v : Plane) := ⟪v-z, orth z⟫
  have hn (v) (hv : v ∈ s) : h v < 0 := by
    have hne : v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos : 0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos, pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u, hu, hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m * (-h v)
  have hu0 : y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u, Finset.mem_filter.mpr ⟨hu, hu0⟩⟩
  obtain ⟨has, hya⟩ := Finset.mem_filter.mp ha

  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h, e] using hn a has)
  let x (t : ℝ) := (t / h a) • (a-z) + z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right, real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0 : x 0 = z := by simp [x]
  refine ⟨⟨h, y, ?_, x, hx, ?_, h a, ?_, ?_, ?_⟩, hn a has, x0, ?_⟩
  · intro g
    refine ⟨(⟪z, g⟫ - m * ⟪orth z, g⟫) / ‖z‖^2, ⟪orth z, g⟫ / ‖z‖^2, ⟪z, g⟫, fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq : y (x t) = t / h a * y a := by
      unfold y j h x
      rw [add_sub_cancel_right, real_inner_smul_left, real_inner_smul_left]
      ring
    rw [eq, hya, mul_zero]
  · simpa [x, (hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv, e⟩)
  · have diff (v) (hv : v ∈ s) : Located F (v-z) :=
      fun i => F.sub_mem (ss v hv i) (sz i)
    have rad (v) (hv : v ∈ s) : h v ∈ F := (diff v hv).inner sz
    have tan (v) (hv : v ∈ s) : j v ∈ F := by
      apply (diff v hv).inner
      intro i
      fin_cases i
      · simpa [orth] using F.neg_mem (sz 1)
      · simpa [orth] using sz 0
    have ratio : m ∈ F := F.div_mem (tan u hu) (F.neg_mem (rad u hu))
    exact ⟨rad a has, rad, fun v hv => F.sub_mem (tan v hv) (F.mul_mem ratio (F.neg_mem (rad v hv))),
      fun _ ht i => F.add_mem (F.mul_mem (F.div_mem ht (rad a has)) (diff a has i)) (sz i)⟩

namespace Frame

variable (k : Frame s)

def slope (b : Plane) (t : ℝ) := (k.h b - t) / k.y b

def win (b : Plane) : Set ℝ :=
  {t | ∀ c ∈ s, 0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}

lemma cover (t : ℝ) : ∃ b ∈ s, t ∈ k.win b := by
  by_cases h : (s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b, hb, hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b, hs, fun c hc hg => ⟨hp, hw _ (Finset.mem_filter.mpr ⟨hc, hg⟩)⟩⟩
  · exact ⟨_, k.contact, fun c hc hg => (h ⟨c, Finset.mem_filter.mpr ⟨hc, hg⟩⟩).elim⟩

/-- Among the tied maximizers take the one with largest positive y.
Only a point with larger y can overtake it. The first such crossing,
or r if earlier, is the end of this step. -/
lemma advance {t r : ℝ} (hlt : t < r) {F : Subfield ℝ} (ok : k.DefinedOver F) (sr : r ∈ F) :
    ∃ b ∈ s, ∃ u ∈ F, t < u ∧ u ≤ r ∧ t ∈ k.win b ∧ u ∈ k.win b ∧
      ∀ z, u < z → z ≤ r → z ∉ k.win b := by
  obtain ⟨b, hb, big⟩ := Finset.exists_max_image (s.filter (fun x => t ∈ k.win x)) k.y (by
    obtain ⟨b,hb,hw⟩ := k.cover t
    exact ⟨b, Finset.mem_filter.mpr ⟨hb,hw⟩⟩)
  obtain ⟨bs,win⟩ := Finset.mem_filter.mp hb
  let N (c : Plane) := k.h b * k.y c - k.h c * k.y b
  let D (c : Plane) := k.y c - k.y b
  have cmp (c : Plane) (hc : c ∈ s) (hy : 0 < k.y c) (z : ℝ) :
      k.slope c z ≤ k.slope b z ↔ z * D c ≤ N c := by
    rw [slope,slope,div_le_div_iff₀ hy (win _ hc hy).1]
    unfold N D
    constructor <;> intro h <;> linarith only [h]
  let L := s.filter (fun c => 0 < k.y c ∧ k.y b < k.y c)
  let A := insert r (L.image (fun c => N c / D c))
  obtain ⟨u,hu,first⟩ := Finset.exists_min_image A id (Finset.insert_nonempty ..)
  have before : u ≤ r := first r (Finset.mem_insert_self ..)
  have cut : t < u ∧ u ∈ F := by
    rcases Finset.mem_insert.mp hu with h|h
    · exact h ▸ And.intro hlt sr
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨cs,cy,cb⟩ := Finset.mem_filter.mp hc
    refine ⟨(lt_div_iff₀ (sub_pos.mpr cb : 0 < D c)).mpr ?_, F.div_mem
      (F.sub_mem (F.mul_mem (ok.height b bs) (ok.side c cs))
        (F.mul_mem (ok.height c cs) (ok.side b bs))) (F.sub_mem (ok.side c cs) (ok.side b bs))⟩
    have lt : k.slope c t < k.slope b t := by
      refine (win _ cs cy).2.lt_of_ne fun eq => cb.not_ge (big c (Finset.mem_filter.mpr ⟨cs,?_⟩))
      exact fun x xs xy => ⟨cy, (win _ xs xy).2.trans_eq eq.symm⟩
    rw [slope,slope,div_lt_div_iff₀ cy (win _ cs cy).1] at lt
    unfold N
    linarith only [lt]
  refine ⟨b,bs,u,cut.2,cut.1,before,win,?_,?_⟩
  · intro c cs cy
    refine ⟨(win _ cs cy).1,(cmp c cs cy u).mpr ?_⟩
    rcases lt_or_ge (k.y b) (k.y c) with cb|cb
    · exact (le_div_iff₀ (sub_pos.mpr cb : 0 < D c)).mp (first _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨cs,cy,cb⟩))))
    exact (mul_le_mul_of_nonpos_right cut.1.le (sub_nonpos.mpr cb : D c ≤ 0)).trans
      ((cmp c cs cy t).mp (win _ cs cy).2)
  · intro z lo hi wz
    obtain ⟨c,hc,eq⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hu).resolve_left (lo.trans_le hi).ne)
    obtain ⟨cs,cy,cb⟩ := Finset.mem_filter.mp hc
    exact lo.not_ge (eq ▸ (le_div_iff₀ (sub_pos.mpr cb : 0 < D c)).mpr
      ((cmp c cs cy z).mp (wz c cs cy).2))

lemma max_diff {a b c m : ℝ} (hm : b ≤ m) (hc : a ≤ max c m)
    (h : a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind

lemma increment {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) (g : Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t, b, k.x u} g - support {k.x t, b} g := by
  have hs : s.Nonempty := ⟨_, hb⟩
  obtain ⟨r, q, p, hg⟩ := k.repr g
  have he (z) : ⟪k.x z, g⟫ = r * z + p := by rw [hg, k.hx, k.yx, mul_zero, add_zero]
  simp only [ins hs, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
    support_one]
  refine max_diff (le_support hb g) ?_ ?_
  · rcases le_total 0 r with hr|hr
    · rw [he, he]
      exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
      rw [he, he]
      linarith only [mul_le_mul_of_nonpos_left ht hr]
  intro htu hbu
  have hr : 0 ≤ r := by
    rw [he, he] at htu
    by_contra! hr
    linarith only [htu, mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support, dite_eq_left hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)

  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he, hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z : ℝ} (hz : z ∈ k.win b) :
      (⟪c, g⟫ - ⟪k.x z, g⟫) * k.y b ≤ (⟪b, g⟫ - ⟪k.x z, g⟫) * k.y c := by
    rw [he, hg, hg]
    linarith only [mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
  rcases le_total ⟪b, g⟫ ⟪k.x t, g⟫ with h|h
  · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
    linarith only [proj htb, mul_le_mul_of_nonneg_right h hp.le]
  · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
    rcases le_total (k.y b) (k.y c) with h'|h'
    · linarith only [proj hub, mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
    · linarith only [proj htb, mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]

end Frame

/-- A single cap, exact for the width increment. -/
structure Step (s t : Finset Plane) (a b c : Plane) : Prop where
  left : a ∈ s
  right : b ∈ s
  fresh : c ∉ s
  ne : t.Nonempty
  sub : t ⊆ insert c s
  exact_gain : width t - width s = perim3 a b c - dist a b

/-- Chain with a length budget. -/
inductive Chain (F : Subfield ℝ) : Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain F s s n
  | cons {s t u a b c n} : Located F a → Located F b → Located F c →
      Step s t a b c → Chain F t u n → Chain F s u (n + 1)

namespace Frame

variable (k : Frame s)

def stage (t : ℝ) := insert (k.x t) s

lemma step {t u : ℝ} (ht : k.start ≤ t) (hu : t < u)
    {b : Plane} (hb : b ∈ s) (htb : t ∈ k.win b) (hub : u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    apply ((planar _).sub (planar _)).unique
    rw [show (fun P => support (k.stage u) P - support (k.stage t) P) = _ from funext (k.increment ht hu hb htb hub)]
    exact (planar _).sub (planar _)

lemma chain {t r : ℝ} (ht : k.start ≤ t) (hr : t ≤ r) {F : Subfield ℝ}
    (ok : k.DefinedOver F) (ss : ∀ x ∈ s, Located F x) (st : t ∈ F) (sr : r ∈ F)
    {B : Finset Plane} (keep : ∀ b ∈ s, ∀ z, t < z → z ≤ r → z ∈ k.win b → b ∈ B) :
    Chain F (k.stage t) (k.stage r) B.card := by
  induction B using Finset.strongInductionOn generalizing t with
  | _ B ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    obtain ⟨b,bs,u,su,lo,hi,bt,bu,gone⟩ := k.advance hlt ok sr
    have hb := keep b bs u lo hi bu
    rw [← Finset.card_erase_add_one hb]
    refine .cons (ok.point t st) (ss b bs) (ok.point u su) (k.step ht lo bs bt bu)
      (ih _ (Finset.erase_ssubset hb) (ht.trans lo.le) hi su ?_)
    intro c cs z lt le win
    refine Finset.mem_erase.mpr ⟨?_, keep c cs z (lo.trans lt) le win⟩
    rintro rfl
    exact gone z lt le win

end Frame

/-- Add an exposed point in at most one step per old point. -/
theorem chain {z : Plane} (hs : s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖)
    {F : Subfield ℝ} (ss : ∀ x ∈ s, Located F x) (sz : Located F z) :
    Chain F s (insert z s) s.card := by
  by_cases hz : z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k, hk, e, ok⟩ := frame hs hz hm ss sz
  simpa only [Frame.stage, Finset.insert_eq_of_mem k.contact, e] using
    k.chain le_rfl hk.le ok ss ok.start F.zero_mem (B := s) (fun _ hb _ _ _ _ => hb)

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
