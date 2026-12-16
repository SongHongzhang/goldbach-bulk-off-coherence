import Mathlib

namespace BOC.AxisPolar

theorem basis (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem lever {p : ℝ} (hp : 0 < p) :
    1+((1-p)/p-1)*p = 2*(1-p) := by
  field_simp
  ring

theorem uniform {p t : ℝ} (h : t ≤ 4*p*(1-p)) :
    (p-1/2)^2 ≤ (1-t)/4 := by nlinarith

theorem energy (p : ℝ) : p - p^2 = 1/4-(p-1/2)^2 := by ring

theorem bit {u : ℝ} (h : u = 0 ∨ u = 1) : (u-1/2)^2 = 1/4 := by
  rcases h with h|h <;> rw [h] <;> norm_num

theorem commutator (x y p : ℝ) : (x*p-p*y)^2 = (x-y)^2*p^2 := by ring

theorem codes {α : Type*} [Fintype α] (x d : α → ℝ) (l : ℝ)
    (h : ∀ i, l/4 ≤ d i) :
    l/4 * (∑ i, x i^2) ≤ ∑ i, d i * x i^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem sharpen {m d r : ℝ} (h : d*(m/2) ≤ r/2) : d*m ≤ r := by linarith

theorem charge {m k r d : ℝ} (hd : 0 < d) (h : d*(m-k) ≤ r) :
    m-r/d ≤ k := by
  rw [sub_le_comm, le_div_iff₀ hd]
  linarith

theorem scale {x c u : ℝ} (hx : 0 ≤ x) (h : x ≤ 4*c*u) : 0 ≤ c*u := by
  linarith

#print axioms basis
#print axioms lever
#print axioms uniform
#print axioms energy
#print axioms bit
#print axioms commutator
#print axioms codes
#print axioms sharpen
#print axioms charge
#print axioms scale

end BOC.AxisPolar
