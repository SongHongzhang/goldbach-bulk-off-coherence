import Mathlib

namespace BOC.HeightLoom

open Finset

theorem joint {F : Type*} [CommRing F] {ι κ : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : ι → κ → F) (t : ι → F) (m : F) (c : ι)
    (g : ∀ x y, ∑ j, A x j * A y j = if x=y then m else 0) :
    ∑ j, (∑ a, t a * A a j) * A c j = t c * m := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, g]
  simp [mul_ite]

theorem detect {F : Type*} [CommRing F] (m t : F)
    (h : IsUnit m) (ht : t ≠ 0) : m*t ≠ 0 := by
  intro e
  exact ht (h.mul_left_cancel (e.trans (mul_zero m).symm))

theorem ratio (a v s : ℝ) (ha : 0 < a) (hv : 0 < v)
    (g : (a/v)^2 ≤ 8*s) : 1/(8*v^2) ≤ s/a^2 := by
  rw [div_pow,div_le_iff₀ (by positivity)] at g
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem conditional (p q v w δ : ℝ) (hp : 0 < p)
    (hv : 0 < v) (hd : 0 ≤ δ) (hs : δ ≤ 1/2)
    (a : |v*p-1| ≤ δ) (b : |v*w*q-1| ≤ δ) :
    |w*(q/p)-1| ≤ 4*δ := by
  have e : w*(q/p)-1=(v*w*q-v*p)/(v*p) := by field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hv hp), div_le_iff₀ (mul_pos hv hp)]
  have h : 1/2 ≤ v*p := by linarith [(abs_le.mp a).1]
  apply le_trans (b := 2*δ)
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]
  · nlinarith

theorem example17 :
    (4*8*17*97 : ZMod 289) = 170 ∧
    (4*8*3*(17*97) : ZMod 289) = 221 ∧
    (4*8*5*289 : ZMod 97) = 68 := by decide

theorem exampleNorm :
    |(4*4131 : ℤ)^2-2*(4*4063)^2| = 255212432 ∧
    (1649 : ℤ) ∣ 255212432 := by norm_num

#print axioms joint
#print axioms detect
#print axioms ratio
#print axioms conditional
#print axioms example17
#print axioms exampleNorm

end BOC.HeightLoom
