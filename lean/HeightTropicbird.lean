import Mathlib

namespace BOC.HeightTropicbird

theorem divisorShare (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * (1/(1+((k-1 : ℕ) : ℝ))) = 1 := by
  rw [Nat.cast_sub hk, Nat.cast_one]
  have h : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [show (1:ℝ)+((k:ℝ)-1)=k by ring, one_div, mul_inv_cancel₀ h.ne']

theorem noTwoLarge (q r t : ℕ) (hq : t < q*r) (h : q*r ∣ t) (ht : 0 < t) :
    False := (not_lt.mpr (Nat.le_of_dvd ht h)) hq

theorem splitPoint (p q y : ℝ) (hp : p ≤ y) (hy : 0 < y) (hq : 0 < q)
    (h : y^2 < p*q) : y < q := by nlinarith

theorem moveCut (p q m : ℝ) (hp : 0 < p) : m/p < q ↔ m < p*q := by
  rw [div_lt_iff₀ hp, mul_comm q]

theorem primeMain (l : ℝ) (hl : 2 < l) :
    (1-1/l)*(1-1/(l-1)) = 1-2/l := by
  have h : 0 < l := by linarith
  have h' : l-1 ≠ 0 := by linarith
  field_simp
  ring

theorem sideSize :
    ((513/1000:ℚ)-1/2)*(1-1026/1000+((1/2:ℚ)+513/1000)/2)
    =12493/2000000 := by norm_num

theorem reduce (c d a b : ℝ) (h : c=d+2*b) :
    c-a=d-(a-2*b) := by linarith

theorem roughPower : 325*(3/2000:ℚ) > 487/1000 := by norm_num

theorem band (x z b : ℝ) (hx : 0 ≤ x) (hz : 1 ≤ z) (hb : 0 ≤ b) :
    x*b ≤ x*b*z := by
  simpa using mul_le_mul_of_nonneg_left hz (mul_nonneg hx hb)

#print axioms divisorShare
#print axioms noTwoLarge
#print axioms splitPoint
#print axioms moveCut
#print axioms primeMain
#print axioms sideSize
#print axioms reduce
#print axioms roughPower
#print axioms band

end BOC.HeightTropicbird
