import Mathlib

namespace BOC.AxisBias

theorem pad (r a k : ℝ) (ha : |a| ≤ r) :
    let d := 12*(r+|k|+1)
    let p := 2*d/3-r-k
    let m := d/3-r+k
    0 ≤ p ∧ 0 ≤ m ∧ (r+a+p)+(r-a+m)=d ∧
      r-a+m ≤ r+a+p ∧ (r+a+p)-2*(r-a+m)=3*(a-k) := by
  dsimp
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  have h3 := le_abs_self k
  have h4 := neg_le_abs k
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem reduce (p m a k : ℝ) (h : p - 2*m = 3*(a-k)) :
    p*(1/2) ≤ m ↔ a ≤ k := by constructor <;> intro h' <;> linarith

theorem sqGap (p m a k : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m) (h : p-2*m=3*(a-k)) :
    2*(Real.sqrt (p/2)-Real.sqrt m)*(Real.sqrt (p/2)+Real.sqrt m) = 3*(a-k) := by
  nlinarith [Real.sq_sqrt (show 0 ≤ p/2 by positivity), Real.sq_sqrt hm]

theorem rate (p m a k : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m) (h : p-2*m=3*(a-k)) :
    (p-Real.sqrt (2*p*m))*(p+Real.sqrt (2*p*m)) = 3*p*(a-k) := by
  nlinarith [Real.sq_sqrt (show 0 ≤ 2*p*m by positivity), congrArg (fun t => p*t) h]

theorem rateBound (p r u : ℝ) (hp : 0 < p) (hr : 0 ≤ r)
    (hrp : r ≤ p) (h : (p-r)*(p+r)=3*p*u) :
    3*u/2 ≤ p-r ∧ p-r ≤ 3*u := by
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith [sq_nonneg (p-r)]
  · apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hrp)]

theorem dominant (p m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    (Real.sqrt p + Real.sqrt m)^2 ≤ 2*(p+m) := by
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hm, sq_nonneg (Real.sqrt p - Real.sqrt m)]

theorem direction (a k u d η e : ℝ) (hu : 0 < u)
    (hk : k ≤ u*(d+1/1152-η)) (h : a-k ≤ u*e) :
    -1/1152 + η - e ≤ d - a/u := by
  rw [le_sub_comm, div_le_iff₀ hu]
  nlinarith

theorem quarter (r a k : ℝ) (ha : |a| ≤ r) :
    let d := 8*(r+|k|+1)
    let p := 3*d/4-r-k
    let m := d/4-r+k
    0 ≤ p ∧ 0 ≤ m ∧ (r+a+p)+(r-a+m)=d ∧
      r-a+m ≤ r+a+p ∧ (r+a+p)-3*(r-a+m)=4*(a-k) := by
  dsimp
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  have h3 := le_abs_self k
  have h4 := neg_le_abs k
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem heightGap (p m : ℝ) :
    2*(p+m)-min (2*(p+m)) (p+m+4*m) = max (p-3*m) 0 := by
  rcases le_total p (3*m) with h|h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem quarterRate (p m a k : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m) (h : p-3*m=4*(a-k)) :
    (p-Real.sqrt (3*p*m))*(p+Real.sqrt (3*p*m)) = 4*p*(a-k) := by
  nlinarith [Real.sq_sqrt (show 0 ≤ 3*p*m by positivity), congrArg (fun t => p*t) h]

theorem evenCost (z : ℤ) (h : z ≠ 0) : 4 ≤ (2*z)^2 := by
  rcases lt_or_gt_of_ne h with ha|ha
  · nlinarith [show z ≤ -1 by omega]
  · nlinarith [show 1 ≤ z by omega]

end BOC.AxisBias
#print axioms BOC.AxisBias.pad
#print axioms BOC.AxisBias.reduce
#print axioms BOC.AxisBias.sqGap
#print axioms BOC.AxisBias.rate
#print axioms BOC.AxisBias.rateBound
#print axioms BOC.AxisBias.dominant
#print axioms BOC.AxisBias.direction
#print axioms BOC.AxisBias.quarter
#print axioms BOC.AxisBias.heightGap
#print axioms BOC.AxisBias.quarterRate
#print axioms BOC.AxisBias.evenCost
