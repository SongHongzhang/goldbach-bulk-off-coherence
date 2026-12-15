import Mathlib

namespace BOC.BlockMoment
open Finset
variable {ι : Type*}

theorem combine (S : Finset ι) (d : ℕ) (x w : ι → ℂ) (a m : ℕ → ℂ)
    (h : ∀ j < d, ∑ i ∈ S, w i*(x i)^j=m j) :
    (∑ i ∈ S, w i*(∑ j ∈ range d, a j*(x i)^j)) =
      ∑ j ∈ range d, a j*m j := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← h j (mem_range.mp hj), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem response (S : Finset ι) (z : ι → ℂ) (p q : ℂ)
    (hz : ∑ i ∈ S, z i = 0) (h2 : ∑ i ∈ S, z i^2 = 0)
    (hu : ∀ i ∈ S, z i*star (z i)=1) :
    (∑ i ∈ S, z i*(p+star (z i)*q+z i*star q))=S.card*q := by
  have h : ∀ i ∈ S, z i*(p+star (z i)*q+z i*star q) =
      z i*p+q+z i^2*star q := by
    intro i hi
    linear_combination q*(hu i hi)
  rw [sum_congr rfl h, sum_add_distrib, sum_add_distrib,
    ← sum_mul, ← sum_mul, hz, h2]
  simp

theorem cancel (S : Finset ι) (z : ι → ℂ) (p q : ℂ)
    (hz : ∑ i ∈ S, z i = 0) :
    (∑ i ∈ S, (p+star (z i)*q+z i*star q))=S.card*p := by
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← star_sum, hz]
  simp

theorem spread {a b u v : ℝ} (hab : a+1 ≤ b)
    (hu : |u| ≤ 7/16) (hv : |v| ≤ 7/16) : a+u+1/8 ≤ b+v := by
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1]

theorem contract {r d e b : ℝ} (hr : 0 ≤ r) (hd : d ≤ r)
    (he : e ≤ 1/2) (h0 : 0 ≤ e) (hb : b ≤ r/2) : b+e*d ≤ r := by
  nlinarith [mul_le_mul_of_nonneg_left hd h0, mul_le_mul_of_nonneg_right he hr]

theorem powerCost (H L : ℝ) (n : ℕ) (h : H ≠ 0) :
    H * (L/H)^(n+1) = L^(n+1)/H^n := by
  rw [div_pow, pow_succ H]
  field_simp

theorem tail {a b c : ℂ} {r : ℝ} (h : ‖a-b‖ ≤ r) (h' : ‖b-c‖ ≤ r) :
    ‖a-c‖ ≤ 2*r := by
  rw [show a-c=a-b+(b-c) by ring, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h h')

end BOC.BlockMoment

#print axioms BOC.BlockMoment.combine
#print axioms BOC.BlockMoment.response
#print axioms BOC.BlockMoment.cancel
#print axioms BOC.BlockMoment.spread
#print axioms BOC.BlockMoment.contract
#print axioms BOC.BlockMoment.powerCost
#print axioms BOC.BlockMoment.tail
