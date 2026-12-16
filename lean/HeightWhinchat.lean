import Mathlib

namespace BOC.HeightWhinchat

theorem expansion (t u e : ℝ) (ht : 0 < t) (hs : t ≤ 1/2)
    (hu : 0 ≤ u) (hd : 7*t/8 ≤ e)
    (hm : e ≤ t*u + Real.sqrt (t*u)/16) : 5*t/4 < u := by
  by_contra! h
  have hq : Real.sqrt (t*u) ≤ 2*t := by
    apply (Real.sqrt_le_iff).2
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  nlinarith [mul_le_mul_of_nonneg_left hs hu]

theorem rectangle (t u : ℝ) (ht : 1/2 ≤ t) (hu : 1/2 ≤ u)
    (h : t*u ≤ Real.sqrt (t*u)/16) : False := by
  have hp : 1/4 ≤ t*u := by nlinarith
  nlinarith [Real.sq_sqrt (show 0 ≤ t*u by linarith),
    sq_nonneg (Real.sqrt (t*u)-2)]

theorem reverseExpansion (t u : ℝ) (h : 5*(1-u)/4 ≤ 1-t) :
    1-u ≤ 4*(1-t)/5 := by linarith

theorem smallGap (a b t u : ℝ) (hb : 0 ≤ b) (hr : 9*a ≤ 10*b)
    (ht : 0 ≤ t) (h : 5*t/4 ≤ u) :
    a*t-b*u ≤ -(a*t)/8 := by
  nlinarith [mul_le_mul_of_nonneg_left h hb, mul_le_mul_of_nonneg_right hr ht]

theorem largeGap (a b t u : ℝ) (hb : 0 ≤ b) (hr : 10*b ≤ 11*a)
    (ht : t ≤ 1) (h : 1-u ≤ 4*(1-t)/5) :
    a*t-b*u ≤ a-b-3*(a-a*t)/25 := by
  nlinarith [mul_le_mul_of_nonneg_left h hb,
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr ht)]

theorem twoEnds (s a b v : ℝ) (hs : 0 < s) (ht : s < a)
    (h : s-v ≤ -s/8 ∨ s-v ≤ a-b-3*(a-s)/25) :
    s-v < max 0 (a-b) := by
  rcases h with h|h
  · exact lt_of_lt_of_le (by linarith : s-v < 0) (le_max_left _ _)
  · exact lt_of_lt_of_le (by linarith : s-v < a-b) (le_max_right _ _)

theorem uncovered (a b : ℝ) :
    a-min a b = max 0 (a-b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, max_eq_left (by linarith : a-b ≤ 0), sub_self]
  · rw [min_eq_right h, max_eq_right (by linarith : 0 ≤ a-b)]

theorem pairTotal (p q a b : ℝ) :
    min (q+a-b) (p-a+b) = a+b+min (q-2*b) (p-2*a) := by
  rw [add_min]
  congr 1 <;> ring

theorem signBudget (a b l y : ℝ) (hl : 0 ≤ l)
    (h : l * max 0 (a-b) ≤ 2*(y+1/2304)) :
    -(1/2304) ≤ y-l*(a-b)/2 := by
  linarith [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (a-b)) hl]

theorem degreeScale (c h b x : ℝ) (hh : 0 < h) (hb : 0 < b) (hx : 0 < x) :
    c*h^2*b*(x/(h*b))/x = c*h := by field_simp

#print axioms expansion
#print axioms rectangle
#print axioms reverseExpansion
#print axioms smallGap
#print axioms largeGap
#print axioms twoEnds
#print axioms uncovered
#print axioms pairTotal
#print axioms signBudget
#print axioms degreeScale
end BOC.HeightWhinchat
