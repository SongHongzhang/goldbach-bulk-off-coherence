import Mathlib

namespace BOC.HeightGreenJay

theorem shear (q w a : ℚ) (h : q ≠ 0) :
    (!![1, a/q; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * !![q, w; 0, q]
      = !![q, w+a; 0, q] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]

theorem minor (q w a : ℤ) :
    Matrix.det (!![w, w+a; q, q] : Matrix (Fin 2) (Fin 2) ℤ) = -a*q := by
  simp [Matrix.det_fin_two]
  ring

theorem extremes (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) :
    2*x*y ≤ x^2+y^2 ∧ x+y ≤ 1+x*y := by
  constructor
  · nlinarith [sq_nonneg (x-y)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

theorem gram (u v t : ℝ) :
    u^2+2*(u+v*(3*t))^2 = 2*(u+v*t)^2+(u+v*(4*t))^2 := by ring

theorem testContent (s a f q : ℤ) (h : IsCoprime (s*f+a) q) :
    IsCoprime (s*f+a) (s*q) ↔ IsCoprime (s*f+a) s := by
  exact ⟨fun k => k.of_isCoprime_of_dvd_right (dvd_mul_right _ _),
    fun k => k.mul_right h⟩

theorem noZero (s a f : ℤ) (ha : a ≠ 0) (hf : |a| < f) :
    s*f+a ≠ 0 := by
  by_cases h : s = 0
  · simpa [h] using ha
  have h1 : 1 ≤ |s| := by have := abs_pos.mpr h; omega
  have h2 : 0 ≤ f := (abs_nonneg a).trans hf.le
  intro he
  have h3 : |s| * f = |a| := by
    rw [← abs_of_nonneg h2, ← abs_mul, show s*f = -a by omega, abs_neg]
  nlinarith

theorem elevenRows (c : ℝ) : (4*c - 5*c, 6*c - 5*c) = (-c,c) := by
  congr 1 <;> ring

#print axioms shear
#print axioms minor
#print axioms extremes
#print axioms gram
#print axioms testContent
#print axioms noZero
#print axioms elevenRows

end BOC.HeightGreenJay
