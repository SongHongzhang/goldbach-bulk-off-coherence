import Mathlib

namespace BOC.MassTriangle

open Finset

theorem affine {p q t r : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h0 : p ≤ r) (h1 : p+q ≤ r) : p+t*q ≤ r := by
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left h1 ht.1]

theorem triangle {a b c x y z : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    3*((a+b+c)*(x+y+z)-3*(a*x+b*y+c*z)) ≤ 2*(a+b+c+x+y+z) := by
  let A := 3*(b+c-2*a)-2
  let B := 3*(a+c-2*b)-2
  let C := 3*(a+b-2*c)-2
  have h : 0+x*A+y*B+z*C ≤ 2*(a+b+c) := by
    have hxy : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        0+u*A+v*B ≤ 2*(a+b+c) ∧ 0+u*A+v*B+C ≤ 2*(a+b+c) := by
      intro u v hu hu' hv hv'
      have k : ∀ w : ℝ, w = 0 ∨ w = C → 0+w+u*A+v*B ≤ 2*(a+b+c) := by
        intro w hw
        apply affine (show v ∈ Set.Icc (0:ℝ) 1 from ⟨hv,hv'⟩)
        · apply affine (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hu,hu'⟩) <;>
            rcases hw with rfl | rfl <;> simp only [A,C,zero_add,add_zero] <;>
            linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]
        · rw [add_right_comm]
          apply affine (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hu,hu'⟩) <;>
            rcases hw with rfl | rfl <;> dsimp [A,B,C] <;>
            linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]
      constructor <;> linarith [k 0 (.inl rfl), k C (.inr rfl)]
    exact affine hz (hxy x y hx.1 hx.2 hy.1 hy.2).1 (hxy x y hx.1 hx.2 hy.1 hy.2).2
  dsimp [A,B,C] at h
  linarith

theorem chain {L : ℕ} (f : ℕ → ℝ) (m : ℝ)
    (h : ∀ j ∈ range L, 2*f j+f (j+1) ≤ 2*m)
    (hf : f 0 - f L ≤ m) :
    3 * ∑ j ∈ range L, f j ≤ (2*L+1)*m := by
  have hs := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range] at hs
  have he := sum_range_succ' f L
  rw [sum_range_succ] at he
  linarith

theorem inverse {u d k : ℝ} (hu : 0 < u) (hd : 0 ≤ u^2+k*d) :
    let m := d/(u+Real.sqrt (u^2+k*d))
    2*u*m+k*m^2 = d := by
  dsimp only
  have hs := Real.sq_sqrt hd
  have hp : 0 < u+Real.sqrt (u^2+k*d) := by positivity
  field_simp
  rw [mul_comm k d] at hs
  linear_combination -d*hs

theorem comparison {u x y k : ℝ} :
    (2*u*x+k*x^2)-(2*u*y+k*y^2) = (x-y)*(2*u+k*(x+y)) := by ring

end BOC.MassTriangle
#print axioms BOC.MassTriangle.affine
#print axioms BOC.MassTriangle.triangle
#print axioms BOC.MassTriangle.chain
#print axioms BOC.MassTriangle.inverse
#print axioms BOC.MassTriangle.comparison
