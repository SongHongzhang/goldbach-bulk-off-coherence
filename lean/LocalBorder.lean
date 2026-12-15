import Mathlib

namespace BOC.LocalBorder

open Finset Matrix

theorem schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℚ) (b : Matrix ι Unit ℚ) (c : Matrix Unit ι ℚ)
    (a : Matrix Unit Unit ℚ) [Invertible D] :
    (Matrix.fromBlocks D b c a).det =
      D.det * (a - c * ⅟D * b) () () := by
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_unique (a - c * ⅟D * b)]

theorem floorError (a s β : ℝ) (hs : 0 < s) (hl : a ≤ s*β) (hu : s*β < a+1) :
    0 ≤ β-a/s ∧ β-a/s < 1/s := by
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by linarith))
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hs]
    linarith

theorem kernel (p s h d : ℕ) (hs : s ≤ d)
    : p^h * p^(d-s) = p^(d+h-s) := by
  rw [← pow_add, show h+(d-s) = d+h-s by omega]

theorem depth (k s t : ℕ) :
    min (k+1-s) t - min (k-s) t = if s ≤ k ∧ k < s+t then 1 else 0 := by
  split <;> omega

theorem geometric {ι : Type*} (s : Finset ι) (e : ι → ℕ) (t : ℝ) :
    (s.card:ℝ) - ∑ i ∈ s, t^(e i) =
      (1-t)*∑ i ∈ s, ∑ k ∈ range (e i), t^k := by
  rw [mul_sum]
  simp_rw [show ∀ n : ℕ, (1-t)*∑ k ∈ range n, t^k = 1-t^n by
    intro n
    rw [← neg_sub t 1, neg_mul, mul_comm, geom_sum_mul]
    ring]
  simp [sum_sub_distrib]

theorem cancel (a b c s : ℤ) : (c+a-s)-(c+b-s) = a-b := by ring

theorem sign (a b x y t : ℝ) (ht : 0 < t) (hx : x = t*a) (hy : y = t*b) :
    x ≤ y ↔ a ≤ b := by
  rw [hx,hy,mul_le_mul_iff_right₀ ht]

theorem borderSign (x r : ℝ) (hr : 0 < r) : |x-r| ≤ |x+r| ↔ 0 ≤ x := by
  rw [← sq_le_sq, show (x+r)^2 = (x-r)^2 + 4*r*x by ring,
    le_add_iff_nonneg_right]
  exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 4*r))

theorem twoShifts (a r t b : ℤ) :
    (t*(a+r)-b)-(t*(a-r)-b) = 2*t*r := by ring

end BOC.LocalBorder
#print axioms BOC.LocalBorder.schur
#print axioms BOC.LocalBorder.floorError
#print axioms BOC.LocalBorder.kernel
#print axioms BOC.LocalBorder.depth
#print axioms BOC.LocalBorder.geometric
#print axioms BOC.LocalBorder.cancel
#print axioms BOC.LocalBorder.sign
#print axioms BOC.LocalBorder.borderSign
#print axioms BOC.LocalBorder.twoShifts
