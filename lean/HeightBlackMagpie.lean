import Mathlib

open scoped Matrix

namespace BOC.HeightBlackMagpie

theorem arch (x y z w : ℝ) :
    (8-2*x-2*z)+(4+(2-2*x)*(2-2*y))+2*(3-2*w)+
      3*(3+2*x)+2*(3+2*y)+(3+2*z) = 40+4*(x*y-w) := by ring

theorem count (x y z : ℝ) :
    x*z + x+y-x*y = x+y-x*(y-z) := by ring

theorem primitive (a b c : ℤ) (h : 2*b+a*c=1) :
    (![2,a] : Fin 2 → ℤ) ᵥ* !![b,-a;c,2] = ![1,0] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> linarith

theorem pair :
    (!![1,0;1,-1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1,0;0,2] * !![1,1;0,1]
    = !![1,1;1,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem tangent (t : ℝ) (ht : 1 ≤ t) :
    1+t ≤ Real.exp (t * Real.log 2) := by
  have h := Real.add_one_le_exp ((t-1)*Real.log 2)
  rw [show t * Real.log 2 = (t-1)*Real.log 2 + Real.log 2 by ring,
      Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  nlinarith [Real.log_two_gt_d9]

theorem tree (d u : ℝ) (hd : 2 ≤ d) (hu : 0 ≤ u) :
    d + d*u ≤ d-1 + d*Real.exp (u*Real.log 2) := by
  by_cases h : 1 ≤ u
  · nlinarith [tangent u h]
  have b : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ha := Real.add_one_le_exp (u*Real.log 2)
  have hc : 1+u/2 ≤ Real.exp (u*Real.log 2) := by nlinarith
  have he : 1 ≤ d * (1-u/2) := by nlinarith
  nlinarith

theorem mass (r k t : ℝ) :
    r-k+k*t = r-(1-t)*k := by ring

theorem budget (A M D n : ℝ) :
    A-D ≤ A-M+n/2304 ↔ M-n/2304 ≤ D := by constructor <;> intro h <;> linarith

#print axioms arch
#print axioms count
#print axioms primitive
#print axioms pair
#print axioms tangent
#print axioms tree
#print axioms mass
#print axioms budget

end BOC.HeightBlackMagpie
