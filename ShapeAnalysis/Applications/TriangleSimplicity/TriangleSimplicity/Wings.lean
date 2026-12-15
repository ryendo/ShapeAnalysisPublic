import TriangleSimplicity.Moments

/-! Continuous trial functions on the two wings, with v = |ξ|/(2ℓ). -/
noncomputable section
open MeasureTheory
namespace TriangleSimplicity.Ritz

def Pair.map (a : Pair) (g : Poly → Poly) : Pair := ⟨g a.f, g a.g⟩
def short (a : Pair) (n : ℕ) := a.f.length ≤ n ∧ a.g.length ≤ n
def blend (a : Pair) (u v x : ℝ) := u*eval a.f x + v*eval a.g x
def trial (a : Pair) (u v : ℝ) := blend (a.map taper) u v
def power (f : ℝ → ℝ) (k : ℕ) := ∫ x in (0:ℝ)..1, x^k * (f x)^2

theorem trial_eval (a : Pair) (u v x : ℝ) :
    trial a u v x = (10000-2802*x)*blend a u v x := by
  simp only [trial,blend,Pair.map,taper_eval]; ring

theorem trial_derivative (a : Pair) (u v : ℝ) :
    _root_.deriv (trial a u v) = blend ((a.map taper).map deriv) u v := by
  funext x
  exact (((derivative (taper a.f) x).const_mul u).add
    ((derivative (taper a.g) x).const_mul v)).deriv

private theorem add_int {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0:ℝ)..1, f x + g x) =
    (∫ x in (0:ℝ)..1, f x) + ∫ x in (0:ℝ)..1, g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

def massMatrix (k : ℕ) (a : Pair) := gram (fun p q => moment p q k) a

theorem power_eq {a : Pair} {k n : ℕ} (ha : short a n) (hk : n+n+k ≤ 24) (u v : ℝ) :
    form (massMatrix k a) u v = W * power (blend a u v) k := by
  obtain ⟨h₁,h₂⟩ := ha
  simp only [form,massMatrix,gram,moment_eq a.f a.f k (by omega),
    moment_eq a.f a.g k (by omega),moment_eq a.g a.g k (by omega),power]
  have e (x : ℝ) : x^k*(blend a u v x)^2 =
      u^2*(x^k*eval a.f x*eval a.f x) +
      (2*u*v)*(x^k*eval a.f x*eval a.g x) + v^2*(x^k*eval a.g x*eval a.g x) := by
    unfold blend; ring
  simp_rw [e]
  rw [add_int (by fun_prop) (by fun_prop),add_int (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- The continuous form with d rounded up to 0.1401 and π² to 9.87.
The change of variables has a common factor two on the two wings. -/
def integralForm (a : Pair) (l u v : ℝ) :=
  (power (_root_.deriv (trial a u v)) 0 / 4 +
    3.54 * 1401^2 * power (blend a u v) 0) / l +
  l * (9.87 * 10000 * (40000 * power (blend a u v) 1 - 5604 * power (blend a u v) 2)
        - 21.1 * power (trial a u v) 0)

theorem excess_eq {a : Pair} (ha : short a 11) (l u v : ℝ) :
    excess a l u v = 100 * W * integralForm a l u v := by
  have ht : short (a.map taper) 12 := by
    unfold short Pair.map taper; simp only [List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil]; unfold short at ha; omega
  have hd : short ((a.map taper).map deriv) 11 := by
    unfold short Pair.map deriv; simp only [List.length_drop,List.length_map,List.length_zipIdx]
    simp only [short,Pair.map] at ht; omega
  have H (p : Pair) (k : ℕ) {n : ℕ} (hp : short p n) (hk : n+n+k ≤ 24) :
      (W:ℝ) * power (blend p u v) k = form (massMatrix k p) u v :=
    (power_eq hp hk u v).symm
  have hs : form (gram stiffness a) u v =
      25*form (massMatrix 0 ((a.map taper).map deriv)) u v +
      354*1401^2*form (massMatrix 0 a) u v := by
    simp only [form,gram,stiffness,massMatrix,Pair.map]; push_cast; ring
  have hj : form (gram slack a) u v =
      2110*form (massMatrix 0 (a.map taper)) u v -
      987*10000*(40000*form (massMatrix 1 a) u v - 5604*form (massMatrix 2 a) u v) := by
    simp only [form,gram,slack,massMatrix,Pair.map]; push_cast; ring
  rw [excess,hs,hj,integralForm,trial_derivative,trial,← H _ 0 ht (by decide),
    ← H _ 0 hd (by decide),← H _ 0 ha (by decide),← H _ 1 ha (by decide),← H _ 2 ha (by decide)]
  ring

theorem eval_one (p : Poly) : eval p 1 = (p.sum:ℝ) := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => rw [eval_cons,ih,List.sum_cons]; push_cast; ring

theorem joins {p q : Poly} (h : joined p q = true) :
    p.length = 11 ∧ q.length = 11 ∧ eval p 1 = 0 ∧ eval q 1 = 0 ∧ eval p 0 = eval q 0 := by
  simp only [joined,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  refine ⟨h₁,h₂,by simp [eval_one,h₃],by simp [eval_one,h₄],?_⟩
  cases p <;> cases q <;> simp [eval_cons] at h₁ h₂ h₅ ⊢
  exact_mod_cast h₅

theorem continuous_certificate {s : ℝ} (hs : 0 ≤ s) (ht : s < 1) :
    ∃ p ∈ pieces, (p.lo:ℝ) ≤ 64*s ∧ 64*s ≤ p.hi ∧ ∀ u v,
      trial p.left u v 1 = 0 ∧ trial p.right u v 1 = 0 ∧
      trial p.left u v 0 = trial p.right u v 0 ∧
      integralForm p.left (1+s) u v + integralForm p.right (1-s) u v ≤ 0 := by
  obtain ⟨p,hp,a,b,h⟩ := verified hs ht
  have hcheck : ∀ q ∈ pieces, joined q.left.f q.right.f = true ∧
      joined q.left.g q.right.g = true := by
    have he : pieces.all (fun q => joined q.left.f q.right.f && joined q.left.g q.right.g) =
        true := by decide +kernel
    simpa only [List.all_eq_true,Bool.and_eq_true] using he
  obtain ⟨l₁,r₁,e₁,d₁,t₁⟩ := joins (hcheck p hp).1
  obtain ⟨l₂,r₂,e₂,d₂,t₂⟩ := joins (hcheck p hp).2
  refine ⟨p,hp,a,b,fun u v => ⟨?_,?_,?_,?_⟩⟩
  · simp [trial_eval,blend,e₁,e₂]
  · simp [trial_eval,blend,d₁,d₂]
  · simp only [trial_eval,blend,t₁,t₂]
  · have H := h u v
    rw [excess_eq (a:=p.left) ⟨l₁.le,l₂.le⟩,excess_eq (a:=p.right) ⟨r₁.le,r₂.le⟩,
      ← mul_add] at H
    exact nonpos_of_mul_nonpos_right H (by norm_num [W])

end TriangleSimplicity.Ritz
