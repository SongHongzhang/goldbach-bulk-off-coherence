import Mathlib

namespace BOC.HeightBufflehead

theorem cyclicEntry (x y z t u v : ℝ) :
    (x*z*y)*t*(v*z*u) = x*(z*(y*t*v)*z)*u := by ring

theorem pencil (p q r s t u x : ℝ) :
    (p*r-q^2)*(s*u-t^2) - x^2*(p*s+2*q*t+r*u)+x^4 =
    (p*s+q*t-x^2)*(q*t+r*u-x^2) - (p*t+q*u)*(q*s+r*t) := by ring

theorem crossings (m e n k : ℝ) (hn : 2*(m-25*e/4) ≤ n)
    (hm : 25*e ≤ m) (hc : n-m ≤ k) :
    m/2 ≤ k ∧ 25*e ≤ 2*k := by constructor <;> linarith

theorem volume (u v w a : ℝ) (ha : 0 < a)
    (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hv' : v ≤ 5/(2*a)) (hw' : w ≤ 5/(2*a))
    (h : 1 ≤ u^2*v*w) : 2*a/5 ≤ u := by
  have h1 := mul_le_mul hv' hw' hw (by positivity)
  rw [mul_assoc] at h
  have h2 := h.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg u))
  field_simp at h2
  nlinarith

theorem fromProduct (m r a x y : ℝ) (ha : 0 < a) (hm : 0 ≤ m)
    (hr : m/2 ≤ r) (hx : 2*a/5 ≤ x) (hy : r*x^2 ≤ y) :
    2*a^2*m/25 ≤ y := by
  have h : (2*a/5)^2 ≤ x^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ r by linarith),
    mul_le_mul_of_nonneg_right hr (sq_nonneg (2*a/5))]

theorem smallMark (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (hb : a ≤ 5) :
    a^2*m/25 ≤ m := by
  nlinarith [mul_le_mul_of_nonneg_right (show a^2 ≤ 25 by nlinarith) hm]

theorem combine (m e a q : ℝ) (ha : 0 < a) (he : 0 ≤ e) (hq : 0 ≤ q)
    (h : 25*e ≤ m → a^2*m/25 ≤ q) : m ≤ 25*e+25*q/a^2 := by
  by_cases hm : 25*e ≤ m
  · have g := h hm
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < a^2)]
    nlinarith [mul_nonneg he (sq_nonneg a)]
  · exact le_add_of_le_of_nonneg (le_of_not_ge hm) (by positivity)

#print axioms cyclicEntry
#print axioms pencil
#print axioms crossings
#print axioms volume
#print axioms fromProduct
#print axioms smallMark
#print axioms combine

end BOC.HeightBufflehead
