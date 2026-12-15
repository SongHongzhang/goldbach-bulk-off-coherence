import Mathlib

namespace BOC.HessenRead

theorem stepCost (m k t u v : ℕ) (h : t < k)
    (hu : u ≤ k + m + 1) (hv : t ≤ v + m + 1) :
    u < (4*m+4)*(k-t)+v := by
  have h₁ : m+1 ≤ (m+1)*(k-t) := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : k-t ≤ (m+1)*(k-t) := Nat.le_mul_of_pos_left _ (by omega)
  rw [show 4*m+4 = 4*(m+1) by omega, mul_assoc]
  omega

theorem columnCost (m k u v : ℕ) (hu : u ≤ k+m+1) (hv : k ≤ v+m+1) :
    u < 4*m+4+v := by omega

theorem spacing (m k a b c : ℤ) (ha : k-1-(m+1) ≤ a)
    (hb : b ≤ k+(m+1)) (hc : k+1-(m+1) ≤ c) :
    4*m+4 ≤ (2*(4*m+4)*k+c-b)-(2*(4*m+4)*(k-1)+b-a) := by
  linarith

theorem runChange (x y u v : ℤ) (hx : x = y+1) (hu : u = v+1) :
    x-u = y-v := by omega

theorem transfer (a b : ℕ) (z : ℝ) :
    (z^a+z^(b+1))-(z^(a+1)+z^b) = (1-z)*(z^a-z^b) := by
  rw [pow_succ, pow_succ]
  ring

theorem positive (a b : ℕ) (z : ℝ) (hz : 0 < z) (hu : z < 1) (h : a < b) :
    z^(a+1)+z^b < z^a+z^(b+1) := by
  rw [← sub_pos, transfer]
  refine mul_pos (by linarith) (sub_pos.mpr ?_)
  rw [← Nat.add_sub_of_le h.le, pow_add]
  exact mul_lt_of_lt_one_right (by positivity) (pow_lt_one₀ hz.le hu (by omega))

theorem residue (y i q : ℤ) (hq : 0 < q) (hi : 1 ≤ i) (hu : i < q)
    (hy : -q < y) (ht : y < q) (h : q ∣ y-i) :
    y = i ∨ y = i-q := by
  obtain ⟨b, hb⟩ := h
  have hl : -2 < b := by
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle hq.le]
  have hh : b < 1 := by
    by_contra! hge
    nlinarith [mul_le_mul_of_nonneg_left hge hq.le]
  rcases show b = -1 ∨ b = 0 by omega with h₁|h₁ <;> rw [h₁] at hb <;> omega

end BOC.HessenRead
#print axioms BOC.HessenRead.stepCost
#print axioms BOC.HessenRead.columnCost
#print axioms BOC.HessenRead.spacing
#print axioms BOC.HessenRead.runChange
#print axioms BOC.HessenRead.transfer
#print axioms BOC.HessenRead.positive
#print axioms BOC.HessenRead.residue
