import Mathlib

namespace BOC.HeightExcess

open Finset
variable {ι : Type*} [Fintype ι]

theorem moment (x a z : ℝ) :
    (1+x*(z-1))^2 + (1+a)*x*(1-x)*(z-1)^2 =
    1-x+x*z^2+a*x*(1-x)*(z-1)^2 := by ring

theorem correction (l : ℝ) (hl : 3 ≤ l) :
    1 ≤ (1+6/l)*(1-2/l) := by
  have hp : 0 < l := by linarith
  field_simp
  nlinarith

theorem oneRoot (l : ℝ) (hl : 2 ≤ l) :
    1 ≤ (1+6/l)*(1-1/l) := by
  have hp : 0 < l := by linarith
  field_simp
  nlinarith

theorem center (x y a : ι → ℝ) :
    ∑ i, (x i - a i)*(y i - a i) =
    ∑ i, (x i*y i - a i*(x i+y i) + (a i)^2) := by
  apply sum_congr rfl
  intros
  ring

theorem triangle (x : ι → ℝ) :
    (∑ i, x i)^2 = ∑ i, ∑ j, x i*x j := by
  rw [sq, sum_mul]; simp_rw [mul_sum]

theorem cut (d m : ℕ) :
    d*(m%d) ≤ d*m := Nat.mul_le_mul_left d (Nat.mod_le _ _)

theorem frequency (a b : ι → ℝ) (c d m : ℝ)
    (ha : ∀ i, a i ≤ c) (hb : ∀ i, 0 ≤ b i)
    (hc : 0 ≤ c) (hs : ∑ i, b i ≤ d*m) :
    ∑ i, a i*b i ≤ c*(d*m) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hc)
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hb i)

theorem tail (x c a h z : ℝ) (ha : h*a ≤ c)
    (hx : x ≤ h*(a+z)) :
    (max (x-c) 0)^2 ≤ h^2*z^2 := by
  rw [← mul_pow]
  rw [max_def]
  split
  · simpa using sq_nonneg (h*z)
  · apply pow_le_pow_left₀ (by linarith) (by nlinarith)

theorem pay (H M Q W : ℝ) (hh : 0 < H) (hm : 0 < M) (hq : 0 < Q) :
    (H^2/M)^2 / Q * (Q*M*W/H^3) = H*W/M := by field_simp

theorem gain (H M : ℝ) (hh : 1 ≤ H) (hm : H^8 ≤ M) :
    H/M ≤ 1/H^7 := by
  have ht : 0 < H := by linarith
  have hu : 0 < M := lt_of_lt_of_le (by positivity) hm
  rw [div_le_div_iff₀ hu (by positivity)]
  nlinarith [show H * H^7 = H^8 by ring]

theorem average (u v : ℝ) :
    (1-u)*v+u*v=v := by ring

#print axioms average
#print axioms moment
#print axioms correction
#print axioms oneRoot
#print axioms center
#print axioms triangle
#print axioms cut
#print axioms frequency
#print axioms tail
#print axioms pay
#print axioms gain

end BOC.HeightExcess
