import Mathlib

open Finset ArithmeticFunction Real intervalIntegral
open scoped ArithmeticFunction.Moebius

namespace BOC.ParityTransfer

/-- Reflect a test function in the logarithm of a squarefree integer. -/
theorem reflect {n : ℕ} (hn : Squarefree n) (f : ℝ → ℝ) :
    (∑ a ∈ n.divisors, (μ a : ℝ) * f (Real.log n - Real.log a)) =
      (μ n : ℝ) * ∑ d ∈ n.divisors, (μ d : ℝ) * f (Real.log d) := by
  rw [mul_sum, ← Nat.sum_divisorsAntidiagonal'
      (n := n) (f := fun _ d => (μ n : ℝ) * ((μ d : ℝ) * f (Real.log d))),
      Nat.sum_divisorsAntidiagonal (fun _ d => (μ n : ℝ) * ((μ d : ℝ) * f (Real.log d)))]
  refine sum_congr rfl fun a ha => ?_
  have ha' := (Nat.pos_of_mem_divisors ha).ne'
  have had := (Nat.mem_divisors.mp ha).1
  have hs : Squarefree (a*(n/a)) := by rw [Nat.mul_div_cancel' had]; exact hn
  obtain ⟨hc,_,hsd⟩ := Nat.squarefree_mul_iff.mp hs
  have e : μ n * μ (n/a) = μ a := by
    have he := isMultiplicative_moebius.map_mul_of_coprime hc
    rw [Nat.mul_div_cancel' had] at he
    rw [he, mul_assoc, ← sq, moebius_sq_eq_one_of_squarefree hsd, mul_one]
  rw [Nat.cast_div had (Nat.cast_ne_zero.mpr ha'), Real.log_div
    (Nat.cast_ne_zero.mpr hn.ne_zero) (Nat.cast_ne_zero.mpr ha'),
    ← mul_assoc, ← Int.cast_mul, e]

/-- On the outer arc, the barrier normalized by the radius is cotangent. -/
theorem arc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hc : x^2+y^2=1) :
    x ≤ 4*x*y / ((1-(x^2-y^2))^2 + (2*x*y)^2) := by
  have he : (1-(x^2-y^2))^2 + (2*x*y)^2 = 4*y^2 := by
    linear_combination (x^2+y^2-1) * hc
  rw [he, le_div_iff₀ (by positivity)]
  have h : y ≤ 1 := by nlinarith [sq_nonneg x]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*x*y by positivity)]

theorem distance (x y : ℝ) :
    (1-(x^2+y^2))^2 ≤ (1-(x^2-y^2))^2 + (2*x*y)^2 := by
  nlinarith [sq_nonneg (2*y)]

theorem quadrant (a b : ℝ) :
    (∫ t in (0:ℝ)..(π/2), a * cos t + b * sin (2*t)) = a+b := by
  have h (t : ℝ) : HasDerivAt (fun x => a * sin x - b/2 * cos (2*x))
      (a * cos t + b * sin (2*t)) t := by
    have hc := ((hasDerivAt_id' t).const_mul (2:ℝ)).cos
    convert ((hasDerivAt_sin t).const_mul a).sub (hc.const_mul (b/2)) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp
  ring

theorem budget (L : ℝ) (h : 0 < L) :
    ((1-39/40)-2/(256*(1-1/256^2)^2)) * (1024*L) / π > 4*L := by
  rw [gt_iff_lt, lt_div_iff₀ pi_pos]
  have hp := mul_lt_mul_of_pos_left pi_lt_four h
  linarith

end BOC.ParityTransfer

#print axioms BOC.ParityTransfer.reflect
#print axioms BOC.ParityTransfer.arc
#print axioms BOC.ParityTransfer.distance
#print axioms BOC.ParityTransfer.quadrant
#print axioms BOC.ParityTransfer.budget
