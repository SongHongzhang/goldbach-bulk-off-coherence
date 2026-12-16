import Mathlib

namespace BOC.HeightTakahe
open Finset

theorem entry (m k t a b e : ℤ) :
    m*k*e-m*a-k*b+t = m*k*e + (t-m*a) + (-k*b) := by ring

theorem minor (m k t : ℤ) :
    t*0 - m*k = -(m*k) := by ring

theorem determinant (m k t : ℤ) :
    t*(m*k)-(t-1)*(m*k) = m*k := by ring

theorem gram (m k t : ℝ) :
    (m^2-m*t)*(k^2-k*t) = m*k*(m-t)*(k-t) := by ring

theorem normCount (m k t : ℝ) :
    (t-1)*(m*k)^2 + m*k*(m-t)*(k-t) =
      m*k*t*(m*k-m-k+t) := by ring

theorem swap (m k a b c d : ℤ) :
    (m*a-b)*(k*c-d) + (m*0-b)*(k*0-d)
    - ((m*a-b)*(k*0-d)+(m*0-b)*(k*c-d)) = m*k*a*c := by ring

theorem split (t a b c u v : ℝ) :
    (t-a-b+c)*(u*v) + (a-c)*v + (b-c)*u + c =
     t*u*v + (1-u)*v*a + u*(1-v)*b + (1-u)*(1-v)*c := by ring

theorem contrast (t a b c u v : ℝ) :
    (t*u*v + (1-u)*v*a + u*(1-v)*b + (1-u)*(1-v)*c)
      - v*(t*u+(1-u)*a) - u*(t*v+(1-v)*b) + u*v*t =
    (1-u)*(1-v)*c := by ring

theorem layers (s : Finset ℕ) (v : ℕ → ℕ) (L : ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ range L, w j * ((s.filter fun i => v i ≤ j).card : ℝ) =
      ∑ i ∈ s, ∑ j ∈ range L, if v i ≤ j then w j else 0 := by
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem weightedError (s : Finset ℕ) (a b w : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s, w i ≤ 1)
    (h : ∀ i ∈ s, |a i - b i| ≤ 2) :
    |∑ i ∈ s, w i * (a i - b i)| ≤ 2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ s, w i * 2 := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ ≤ 2 := by rw [← sum_mul]; linarith

theorem anchor (m k t a b e : ℤ) :
    let x := m*k*e - m*a - k*b + t
    x - (-m*a+t) - (-k*b+t) + t = m*k*e := by
  dsimp
  ring

theorem border (m k t u v w : ℤ) :
    let x := m*k*w - m*u - k*v + t
    x - u*(-m+t) - v*(-k+t) + (u+v-1)*t = m*k*w ∧
    (-m*u+t)-t-u*(-m) = 0 ∧ (-k*v+t)-t-v*(-k) = 0 ∧
    (0:ℤ)*t-(-m)*(-k) = -(m*k) := by
  dsimp
  constructor
  · ring
  · refine ⟨?_,?_,?_⟩ <;> ring

theorem tags (p a b x y : ℕ) (h : a+b ≤ x ∨ a+b ≤ y) :
    p^(a+b) ∣ p^x * p^y := by
  rw [← pow_add]
  exact pow_dvd_pow p (by omega)

theorem layer (a b g : ℕ) (h : g ≤ a+b) :
    g < a+b+1 ∧ a+b-g < a+b+1 ∧ a+b < a+b+1 := by omega

#print axioms entry
#print axioms minor
#print axioms determinant
#print axioms gram
#print axioms normCount
#print axioms swap
#print axioms split
#print axioms contrast
#print axioms layers
#print axioms weightedError
#print axioms anchor
#print axioms border
#print axioms tags
#print axioms layer

end BOC.HeightTakahe
