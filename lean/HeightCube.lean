import Mathlib

namespace BOC.HeightCube

theorem cycle (a b c : ℕ) :
    (2^a * 2^b * 2^c : ℕ) = 2^(a+b+c) := by
  simp only [pow_add]

theorem smooth (a b : ℕ) (h : b ≤ a) :
    a.factorial * (b+1).factorial ≤ (a+1).factorial * b.factorial := by
  rw [Nat.factorial_succ, Nat.factorial_succ]
  nlinarith [Nat.mul_le_mul_right (a.factorial * b.factorial) h]

theorem stages (u : ℕ → ℝ) (q t : ℝ) (hq : 0 ≤ q) (ht : 1 ≤ t)
    (init : u 0 = q) (step : ∀ j, u (j+1) ≤ t*(u j+q)) (j : ℕ) :
    u j ≤ (j+1:ℝ)*q*t^j := by
  induction j with
  | zero => simp [init]
  | succ j ih =>
    have hu := mul_le_mul_of_nonneg_left (one_le_pow₀ ht (n := j)) hq
    have hj := mul_le_mul_of_nonneg_left
      (add_le_add ih (show q ≤ q*t^j by simpa using hu)) (show 0 ≤ t by linarith)
    apply (step j).trans
    push_cast
    rw [pow_succ]
    linarith

theorem reuse (u : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (step : ∀ j, u (j+1) ≤ c*u j) (j : ℕ) : u j ≤ c^j*u 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply (step j).trans
    rw [pow_succ']
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih hc

theorem corner : (5:ℚ)^5 / (1*2^4) * 2^4 = 5^5 := by norm_num

theorem balanced (b : ℝ) (h : b^4 = 8) :
    (3*b/5)^4 = 648/625 := by
  rw [div_pow, mul_pow,h]
  norm_num

theorem margin : (23:ℝ)/648 ≤ Real.log (648/625) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (648/625)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

theorem gap (n s z : ℝ) (hs : 0 ≤ s) (hn : 60*s ≤ n)
    (hz : 4*z = Real.log (648/625)) : 7*s/108 ≤ 2*n*z-s := by
  have h := margin
  nlinarith [mul_le_mul_of_nonneg_left h hs,
    mul_le_mul_of_nonneg_right hn (show 0 ≤ z by linarith)]

theorem conclude (n s z m u : ℝ) (hs : 0 ≤ s) (hn : 60*s ≤ n)
    (hz : 4*z = Real.log (648/625)) (hm : 0 ≤ m)
    (h : 2*n*m*z ≤ u+m*s) : 7*m*s/108 ≤ u := by
  nlinarith [mul_le_mul_of_nonneg_right (gap n s z hs hn hz) hm]


#print axioms cycle
#print axioms smooth
#print axioms stages
#print axioms reuse
#print axioms corner
#print axioms balanced
#print axioms margin
#print axioms gap
#print axioms conclude

end BOC.HeightCube
