import Mathlib
namespace BOC.HeightThrush
open Finset

theorem dual {ι : Type*} (s : Finset ι) (a b x : ι → ℝ) (c : ℝ)
    (hu : ∀ i ∈ s, |x i| ≤ 1) (h : ∑ i ∈ s, a i*x i = 0) :
    ∑ i ∈ s, b i*x i ≤ ∑ i ∈ s, |b i-c*a i| := by
  calc
    _ = ∑ i ∈ s, (b i-c*a i)*x i := by
      simp_rw [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, h, mul_zero, sub_zero]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu i hi)

theorem tilt (A B x y m : ℝ) (h : x^2+y^2=1)
    (e : 4*A*B*y^2=m^2-(A-B)^2) :
    ((A-B)*x)^2+((A+B)*y)^2=m^2 := by
  linear_combination (A-B)^2*h + e

theorem cost (L d m y : ℝ) (h : (L^2-d^2)*y^2=m^2-d^2) (k : y^2 ≤ 1) :
    L^2*y^2 ≤ m^2 := by nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg d)]

theorem sharp (a b c d A B m : ℝ) (h : a^2+b^2 ≤ A^2) (g : c^2+d^2 ≤ B^2)
    (e : (a+c)^2+(b+d)^2=m^2) :
    (a-c)^2+(b-d)^2 ≤ (A+B)^2+(A-B)^2-m^2 := by nlinarith

theorem gain (D x y : ℝ) (hd : 0 ≤ D) (hx : 0 ≤ x) (e : x^2+y^2=1) :
    D-D*x ≤ D*y^2 := by
  have hu : x ≤ 1 := by nlinarith [sq_nonneg y]
  nlinarith [mul_le_mul_of_nonneg_left (show 1-x ≤ y^2 by nlinarith) hd]

theorem arc (u v : ℂ) (x y : ℝ) (e : x^2+y^2=1) :
    (((x:ℂ)+Complex.I*y)*u+((x:ℂ)-Complex.I*y)*v) =
    (x:ℂ)*(u+v)+Complex.I*y*(u-v) ∧ ‖(x:ℂ)+Complex.I*y‖^2=1 := by
  constructor
  · ring
  · rw [Complex.sq_norm,Complex.normSq_apply]
    simp [sq] at *
    exact e

theorem recovery (r L a u v C : ℝ) (h : 0 < a) (hl : 0 < L)
    (e : r ≤ (a/L)^2*u+(a/L)*v) (hu : u ≤ C*L^2) (hv : v ≤ C*a*L) :
    r ≤ 2*C*a^2 := by
  calc
    _ ≤ _ := e
    _ ≤ (a/L)^2*(C*L^2)+(a/L)*(C*a*L) := by gcongr
    _ = _ := by field_simp; ring

#print axioms dual
#print axioms tilt
#print axioms cost
#print axioms sharp
#print axioms gain
#print axioms arc
#print axioms recovery
end BOC.HeightThrush
