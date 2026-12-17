import Mathlib

namespace BOC.HeightAnianiau

theorem parity (k j : ℕ) (h : Odd k) :
    (-1:ℤ)^(1+j*k) = -((-1:ℤ)^j) := by
  rw [pow_add, mul_comm j, pow_mul, h.neg_one_pow, pow_one, neg_one_mul]

theorem inverse (z : ℂ) (k : ℕ) (l : ℂ) (hk : Odd k)
    (hz : z^k = -1) :
    (-z/l)^k = 1/l^k := by
  rw [div_pow, hk.neg_pow, hz, neg_neg]

theorem falling (x i l : ℝ) (hl : 0 < l) (hi : 0 ≤ i)
    (hx : x ≤ 4*l) :
    (x-i)/(l*(i+1)) ≤ 4/(i+1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem rising (x i l : ℝ) (hl : 1 ≤ l) (hi : 0 ≤ i) (hx : x ≤ 4*l) :
    (x+i)/(l*(i+1)) ≤ 4/(i+1)+1/l := by
  have : 0 < l := by linarith
  field_simp
  linarith

theorem positiveTail (a b c : ℝ) (hb : b ≤ a/2)
    (hc : 0 ≤ c) : a/2 ≤ a-b+c := by linarith

theorem transfer (x y e t : ℝ) (h : 0 ≤ y-x) (g : y-x ≤ e) :
    x-t ≤ y-t ∧ y-t ≤ x-t+e := by constructor <;> linarith

theorem scale (h l n : ℝ) (hl : l ≠ 0) :
    h^2 / (2*n*l) * l = h^2 / (2*n) := by
  by_cases hn : n = 0
  · simp [hn]
  field_simp

#print axioms parity
#print axioms inverse
#print axioms falling
#print axioms rising
#print axioms positiveTail
#print axioms transfer
#print axioms scale

end BOC.HeightAnianiau
