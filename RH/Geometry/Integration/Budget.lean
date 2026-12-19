module
public import RH.Geometry.Integration.Circle
@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace ArcCost

def circle (f : ℝ → ℝ) (v : ℝ) := Total 0 (2*π) f (2*v)

namespace circle
variable {f g : ℝ → ℝ} {v w : ℝ}

lemma const (c : ℝ) : circle (fun _ => c) (π*c) := by
  refine ⟨fun x => x*c,∅,by fun_prop,fun x _ _ => ?_,by ring⟩
  simpa using (hasDerivAt_id' x).mul_const c

lemma zero : circle (fun _ => 0) 0 := by simpa using const 0

lemma add (u : circle f v) (p : circle g w) :
    circle (fun x => f x + g x) (v+w) := by
  unfold circle; rw [mul_add]; exact Total.add u p

lemma sub (u : circle f v) (p : circle g w) :
    circle (fun x => f x - g x) (v-w) := by
  unfold circle; rw [mul_sub]; exact Total.sub u p

lemma scale (u : circle f v) (c : ℝ) : circle (fun x => c * f x) (c*v) := by
  unfold circle; rw [mul_left_comm]; exact Total.scale u c

lemma compare (u : circle f v) (p : circle g w)
    (h : ∀ x ∈ Ioo (0:ℝ) (2*π), f x ≤ g x) : v ≤ w :=
  le_of_mul_le_mul_left (Total.compare u p (by positivity) h) (by norm_num : (0:ℝ) < 2)

lemma nonneg (u : circle f v) (h : ∀ x, 0 ≤ f x) : 0 ≤ v :=
  zero.compare u (fun x _ => h x)
end circle

/-- A radial majorant is priced by finitely many jumps. At each radius its
angular allowance can be supplied by separate arcs. -/
def Budget (g : Plane → ℝ) (v : ℝ) :=
  ∃ b : ℝ → ℝ, Response cap b v ∧ ∀ r, 0 < r →
    ∃ f, circle f (b r) ∧ ∀ x ∈ Ioo (0:ℝ) (2*π), g (point r x) ≤ f x

namespace Budget
variable {g h : Plane → ℝ} {v w : ℝ}

lemma zero : Budget (fun _ => 0) 0 :=
  ⟨_,Response.zero cap,fun _ _ => ⟨_,circle.zero,fun _ _ => le_rfl⟩⟩

lemma add (u : Budget g v) (p : Budget h w) :
    Budget (fun x => g x + h x) (v+w) := by
  obtain ⟨b,e,hb⟩ := u
  obtain ⟨c,k,hc⟩ := p
  refine ⟨_,e.add k, fun r hr => ?_⟩
  obtain ⟨_,i,m⟩ := hb r hr
  obtain ⟨_,j,n⟩ := hc r hr
  exact ⟨_,i.add j,fun x hx => add_le_add (m x hx) (n x hx)⟩

lemma mono (u : Budget g v) (hyp : ∀ x, g x ≥ h x) : Budget h v := by
  obtain ⟨b,e,hb⟩ := u
  refine ⟨_,e,fun r hr => ?_⟩
  obtain ⟨_,i,m⟩ := hb r hr
  exact ⟨_,i,fun x hx => (hyp _).trans (m x hx)⟩

theorem paid (u : Budget g v) (hn : ∀ x, 0 ≤ g x) {A B : List Pair} {t : ℝ}
    (ht : 0 < t) (ha : ∀ p ∈ A, p.b < 0) (hb : ∀ p ∈ B, p.b < 0)
    (hc : ∀ x, hinges A x - hinges B x ≤ g x) :
    quoteList t A - quoteList t B ≤ v := by
  obtain ⟨b,e,m⟩ := u
  apply bill_le ht ha hb e
  · intro r hr
    obtain ⟨_,q,k⟩ := m r hr
    exact ((circle.sub (bill_total ha hr) (bill_total hb hr))).compare q
      (fun x hx => (hc _).trans (k x hx))
  · intro r hr
    obtain ⟨_,q,k⟩ := m r hr
    exact circle.zero.compare q fun x hx => (hn _).trans (k x hx)
end Budget

def Allowance (g : Plane → ℝ) (v : ℝ) :=
  ∀ w, v < w → ∃ y, Budget g y ∧ y ≤ w

namespace Allowance
variable {g h : Plane → ℝ} {v w : ℝ}

lemma zero : Allowance (fun _ => 0) 0 := fun _ h => ⟨_,Budget.zero,h.le⟩

lemma add (u : Allowance g v) (p : Allowance h w) :
    Allowance (fun x => g x + h x) (v+w) := by
  intro b hb
  obtain ⟨a,ha,ea⟩ := u ((b+v-w)/2) (by linarith)
  obtain ⟨c,hc,ec⟩ := p ((b+w-v)/2) (by linarith)
  exact ⟨_,ha.add hc,by linarith⟩

theorem paid (u : Allowance g v) (hn : ∀ x, 0 ≤ g x) {A B : List Pair} {t : ℝ}
    (ht : 0 < t) (ha : ∀ p ∈ A, p.b < 0) (hb : ∀ p ∈ B, p.b < 0)
    (hc : ∀ x, hinges A x - hinges B x ≤ g x) :
    quoteList t A - quoteList t B ≤ v := by
  by_contra! q
  obtain ⟨w,h₁,h₂⟩ := exists_between q
  obtain ⟨y,b,k⟩ := u w h₁
  exact h₂.not_ge ((b.paid hn ht ha hb hc).trans k)

end Allowance

lemma Allowance.mono {g : Plane → ℝ} {a b : ℝ} (u : Allowance g a) (h : a ≤ b) :
    Allowance g b := fun w hw => u w (h.trans_lt hw)

lemma Allowance.scale {g : Plane → ℝ} {a c : ℝ} (u : Allowance g a) (hc : 0 ≤ c) :
    Allowance (fun P => c * g P) (c*a) := by
  rcases hc.eq_or_lt with rfl|hc
  · simpa only [zero_mul] using Allowance.zero
  intro w hw
  obtain ⟨v,⟨b,j,k⟩,ev⟩ := u (w/c) ((lt_div_iff₀' hc).mpr hw)
  refine ⟨c*v,⟨_,j.scale c,?_⟩,(le_div_iff₀' hc).mp ev⟩
  intro r hr
  obtain ⟨F,H,m⟩ := k r hr
  exact ⟨_,H.scale c,fun x hx => mul_le_mul_of_nonneg_left (m x hx) hc.le⟩

end ArcCost
