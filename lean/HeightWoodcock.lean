import Mathlib
namespace BOC.HeightWoodcock
open Finset

theorem fourth (z : ℂ) (h : z^2=Complex.I) : z^4 = -1 := by
  rw [show 4 = 2*2 by rfl, pow_mul, h, Complex.I_sq]

theorem oddPart (z : ℂ) (j : ℕ) : (z^(2*j+1)+(-z)^(2*j+1))/2=0 := by
  rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
  ring

theorem realPart (z : ℂ) (h : z^2=Complex.I) (j : ℕ) :
    (z^(4*j)+(-z)^(4*j))/2=(-1:ℂ)^j := by
  rw [pow_mul, pow_mul, fourth z h, fourth (-z) (by simpa using h)]
  ring

theorem imagPart (z : ℂ) (h : z^2=Complex.I) (j : ℕ) :
    (z^(4*j+2)+(-z)^(4*j+2))/2=(-1:ℂ)^j*Complex.I := by
  rw [pow_add, pow_add, neg_sq, ← add_mul, mul_div_right_comm, realPart z h, h]

theorem invisible (j : ℕ) : ((-1:ℂ)^j*Complex.I).re=0 := by
  rw [Complex.mul_I_re]
  have t : ((-1:ℂ)^j).im=0 := by
    exact_mod_cast (Complex.ofReal_im ((-1:ℝ)^j))
  simp [t]

theorem splitCount (a b c : ℕ) (h : 2*c < a+b) : c < a ∨ c < b := by omega

theorem rare {ι : Type*} (s : Finset ι) (f : ι → ℕ) (l : ℕ) :
    (s.filter (fun x => l ≤ f x)).card * 2^l ≤ ∑ i ∈ s, 2^(f i) := by
  rw [← smul_eq_mul, ← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (filter_subset _ s))
  intro i hi
  exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hi).2

theorem balance : (2:ℚ)/3-1/16=29/48 ∧ (2:ℚ)/3-1/8=13/24 ∧
    (13:ℚ)/24-(2:ℚ)/3*(7/8)<0 := by norm_num

#print axioms fourth
#print axioms oddPart
#print axioms realPart
#print axioms imagPart
#print axioms invisible
#print axioms splitCount
#print axioms rare
#print axioms balance
end BOC.HeightWoodcock
