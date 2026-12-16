import Mathlib
namespace BOC.HeightShearwater
open Finset

theorem four (x y : ℝ) :
    (1+x+y+x*y)/4=((1+x)/2)*((1+y)/2) := by ring

theorem mask (x y : ℝ) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    (1+x+y+x*y)/4 = if x=1 ∧ y=1 then 1 else 0 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num

theorem outer (k r : ℝ) (h : 0 ≤ k) (hr : k ≤ r) : k^2 ≤ r^2 := by gcongr

theorem orderSum (u v Y m : ℝ) (hY : 0 < Y) (hm : m=Y^2)
    (h : u ≤ Y) (g : v ≤ m/Y) : u+v ≤ 2*Y := by
  have e : m/Y=Y := by rw [hm]; field_simp
  linarith

theorem exponent : (1:ℚ)/8 + 2/3 - 13/48 = 1/2+1/48 := by norm_num

theorem squareCost (x y D : ℝ) (h : |x+y| ≤ D) :
    |x^2-y^2| ≤ D*|x-y| := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem shiftCost (a b x y : ℝ) :
    a*x-b*y=(a-b)*x+b*(x-y) := by ring

theorem recover (u v x y q e : ℝ)
    (hu : |u-x-q| ≤ e) (hv : |v-y| ≤ e) :
    |(u-v)-(x-y)-q| ≤ 2*e := by
  rw [abs_le] at *
  constructor <;> linarith

#print axioms four
#print axioms mask
#print axioms outer
#print axioms orderSum
#print axioms exponent
#print axioms squareCost
#print axioms shiftCost
#print axioms recover
end BOC.HeightShearwater
