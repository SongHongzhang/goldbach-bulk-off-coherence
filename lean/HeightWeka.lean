import Mathlib

namespace BOC.HeightWeka

theorem lower (x : ℝ) (_hx : 0 ≤ x) (h : x ≤ 1) (k : ℕ) :
    1-k*x ≤ (1-x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg x)]

theorem upper (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) (k : ℕ) :
    (1-x)^k ≤ 1-k*x + ((k:ℝ)*x)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hu := lower x hx h k
    linarith [mul_le_mul_of_nonneg_right hu hx, sq_nonneg x,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg x)]

theorem loss (x d : ℝ) (hx : 0 ≤ x) (hd : x ≤ d) : x^2 ≤ d*x := by
  nlinarith

theorem rootStep (x a b : ℝ) (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (k : ℕ) (h : x^(k+1) ≤ a^(k+1) + b*x^k) : x ≤ a+b := by
  by_contra! hg
  have g : a < x := by linarith
  have h1 := mul_lt_mul_of_pos_right hg (pow_pos hx k)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha g.le k) ha
  rw [pow_succ, pow_succ] at h
  nlinarith

theorem reverse (s a n h m : ℝ) (hn : 0 < n) (hh : 0 < h) (hm : 0 < m) :
    n*(s-2*a)/(2*h*m) * (h^2*m/(2*n)) = (s-2*a)*h/4 := by
  field_simp
  ring

#print axioms lower
#print axioms upper
#print axioms loss
#print axioms rootStep
#print axioms reverse

end BOC.HeightWeka
