import Mathlib

namespace BOC.AxisBit

open Finset

theorem empty (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    x*y=1 ↔ x=1 ∧ y=1 := by
  constructor
  · intro h
    have h₁ := Nat.le_mul_of_pos_right x hy
    have h₂ := Nat.le_mul_of_pos_left y hx
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem nonempty (p a b : ℕ) (hp : Nat.Prime p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := hp.dvd_mul.mp h

theorem repeatMass {ι : Type*} (s : Finset ι) (m : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ b) :
    ∑ i ∈ s, (m i)^2 ≤ b * ∑ i ∈ s, m i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1

theorem equalPow (x y k : ℕ) (h : x < y) (hk : 0 < k) :
    x^k < y^k := Nat.pow_lt_pow_left h hk.ne'

theorem soft (a b : ℝ) :
    (a+b)^2 * (2*(a^2+b^2) - (a+b)^2) = (a^2-b^2)^2 := by ring

theorem read (p m b : ℝ) (hm : 0 ≤ m) (hb : m ≤ b+p)
    (h : 0 ≤ b+p) (v : ℝ) (hv : v = (Real.sqrt (b+p) + Real.sqrt m)^2) :
    Real.sqrt (v*(2*(b+p+m)-v))-b = p-m := by
  have e := soft (Real.sqrt (b+p)) (Real.sqrt m)
  rw [Real.sq_sqrt h, Real.sq_sqrt hm] at e
  rw [hv, e, Real.sqrt_sq (sub_nonneg.mpr hb)]
  ring

theorem stability (x y s t d : ℝ) (h : x^2-y^2=(s-t)*(d-s-t))
    (hd : |d-s-t| ≤ 3*(x+y)) (hp : 0 < x+y) : |x-y| ≤ 3*|s-t| := by
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = |(x-y)*(x+y)| := by rw [abs_mul, abs_of_pos hp]
    _ = |(s-t)*(d-s-t)| := by rw [mul_comm (x-y), ← sq_sub_sq, h]
    _ ≤ |s-t| * (3*(x+y)) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = _ := by ring

theorem merge (s p m e : ℝ) (h : |p-m| ≤ e) : |(s+p)-m-s| ≤ e := by
  convert h using 2
  ring

end BOC.AxisBit
#print axioms BOC.AxisBit.empty
#print axioms BOC.AxisBit.nonempty
#print axioms BOC.AxisBit.repeatMass
#print axioms BOC.AxisBit.equalPow
#print axioms BOC.AxisBit.soft
#print axioms BOC.AxisBit.read
#print axioms BOC.AxisBit.stability
#print axioms BOC.AxisBit.merge
