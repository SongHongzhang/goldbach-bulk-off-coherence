import Mathlib

namespace BOC.SparseReflect

theorem root {e d : ℝ} (he : 0 < e) (hd : d^2 ≤ e^2) :
    let c := d / (e + Real.sqrt (e^2 - d^2))
    2*c*e = d*(1+c^2) := by
  dsimp only
  have h := Real.sq_sqrt (sub_nonneg.mpr hd)
  have hp : 0 < e + Real.sqrt (e^2 - d^2) := by positivity
  field_simp
  linear_combination -d * h

theorem reflect {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a r : V)
    (hs : B r a = B a r) (hr : B r r = B a a)
    (c d : ℝ) (hc : 2*c*B a r = d*(1+c^2)) :
    B (a-c • r) (a-c • r) / (1+c^2) = B a a-d := by
  rw [div_eq_iff (show (1+c^2:ℝ) ≠ 0 by positivity)]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hs, hr]
  linear_combination -hc

theorem excess {c d e : ℝ} (hc : 2*c*e = d*(1+c^2)) :
    2*c*e-d = d*c^2 := by linarith

theorem normal {c : ℝ} :
    0 ≤ 1-1/Real.sqrt (1+c^2) ∧ 1-1/Real.sqrt (1+c^2) ≤ c^2/2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1+c^2 by positivity)
  have hn := Real.sqrt_nonneg (1+c^2)
  have h : 1 ≤ Real.sqrt (1+c^2) := by nlinarith [sq_nonneg c]
  have hp : 0 < Real.sqrt (1+c^2) := by positivity
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  · rw [sub_le_comm, le_div_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr h),
      sq_nonneg (Real.sqrt (1+c^2)-1)]

theorem budget {x c r j : ℝ} (hx : -(1+c^2)/1152 ≤ x)
    (hr : 0 ≤ r) (hj : j = x/(1+c^2)+r) : -1/1152 ≤ j := by
  have : -1/1152 ≤ x/(1+c^2) := by
    rw [le_div_iff₀ (show 0 < 1+c^2 by positivity)]
    linarith
  linarith

theorem pair {x y t : ℝ} :
    (x-t*y)*(y-t*x) = (1+t^2)*x*y-t*(x^2+y^2) := by ring

end BOC.SparseReflect
#print axioms BOC.SparseReflect.root
#print axioms BOC.SparseReflect.reflect
#print axioms BOC.SparseReflect.excess
#print axioms BOC.SparseReflect.normal
#print axioms BOC.SparseReflect.budget
#print axioms BOC.SparseReflect.pair
