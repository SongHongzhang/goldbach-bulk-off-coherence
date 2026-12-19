import Mathlib

namespace BOC.HeightHoodedCrow

theorem shiftAndCenter (f C S : ℤ) : f-C+S=f-(C-S) := by ring

theorem threshold (k r t : ℤ) :
    2*(k+max (r-2*t) 0) ≤ r+max (r-2*t) 0+max (2*t-r) 0 ↔ k ≤ t := by
  omega

theorem size (r t : ℤ) (hl : 0 ≤ t) (hu : t ≤ r) :
    r+max (r-2*t) 0+max (2*t-r) 0 ≤ 2*r := by omega

theorem margin (k r t : ℤ) :
    r+max (r-2*t) 0+max (2*t-r) 0-2*(k+max (r-2*t) 0) = 2*(t-k) := by
  omega

theorem pairGram :
    let h : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;1,-1]
    h.transpose*h=2 • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]

theorem grams (x y : ℝ) : (x+y)^2 + (x-y)^2=2*(x^2+y^2) := by ring

theorem degree (k r : ℕ) (h : (4:ℕ)^k ≤ 2^r) : 2*k ≤ r := by
  rw [show 4=(2:ℕ)^2 by decide, ← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem gap (f D threshold k : ℤ) (he : k=f-D) :
    k ≤ f-threshold ↔ threshold ≤ D := by omega

theorem rigidity (u v : ℝ) (h : u^2+v^2 ≤ 2) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    u=1 ∧ v=1 := by constructor <;> nlinarith

#print axioms shiftAndCenter
#print axioms threshold
#print axioms size
#print axioms margin
#print axioms pairGram
#print axioms grams
#print axioms degree
#print axioms gap
#print axioms rigidity

end BOC.HeightHoodedCrow
