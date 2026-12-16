import Mathlib

namespace BOC.HeightPlover

open Finset

theorem translate (n p q u w : ℤ) (h : p+q = n) :
    (u-p)+(w-q) = u+w-n := by omega

theorem reduced (p q u w a b : ℤ) (h : p+q = a) :
    b*(u-p)+(w-q) = b*u+w-a+(1-b)*p := by
  rw [← h]
  ring

theorem collapse (x y z d : ℝ) (hd : 0 < d) (h : 0 ≤ x) (hu : x ≤ d)
    (he : y = x*z/d) : |y| ≤ |z| := by
  rw [he, abs_div, abs_mul, abs_of_pos hd, abs_of_nonneg h,
    div_le_iff₀ hd, mul_comm x]
  exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)

theorem zeroMass (p : ℝ) (hp : 3 ≤ p) :
    (p-1)*((p-1)⁻¹^2)^2 = 1/(p-1)^3 := by
  have h : p-1 ≠ 0 := by linarith
  field_simp

theorem nonzeroMass (p : ℝ) (hp : 3 ≤ p) :
    2/(p-1)^2 + (p-2)/(p-1)^4 ≤ 3/(p-1)^2 := by
  have h : 0 < p-1 := by linarith
  field_simp
  nlinarith [sq_nonneg (p-2)]

theorem groupBound {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (m : ℝ) (h : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ m) :
    ∑ i ∈ s, (a i)^2 ≤ m * ∑ i ∈ s, a i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h i hi).2 (h i hi).1

theorem secondMoment {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (t : ℝ) (ht : 0 < t) :
    ((s.filter fun i => t ≤ |f i|).card : ℝ)*t^2 ≤ ∑ i ∈ s, (f i)^2 := by
  calc
    _ = ∑ _i ∈ s.filter (fun i => t ≤ |f i|), t^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => t ≤ |f i|), (f i)^2 := by
      refine sum_le_sum fun i hi => ?_
      have h := (mem_filter.mp hi).2
      nlinarith [sq_abs (f i)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro i _ _
      exact sq_nonneg _)

theorem transfer (x y z j m : ℝ) (hxy : |x-y| ≤ 1/4608)
    (hy : y ≤ z) (hj : z-m-j ≤ 1/4608)
    (hx : m-1/2304 ≤ x) : -(1/1152) ≤ j := by
  linarith [(abs_le.mp hxy).2]

theorem weightedError (x y H a t : ℝ) (hh : 0 < H)
    (ha : 0 ≤ a) (he : |y-H^2*x| ≤ a*H*x)
    (hm : H^2*x ≤ t) : |y-H^2*x| ≤ a*t/H := by
  apply le_trans he
  rw [le_div_iff₀ hh]
  convert mul_le_mul_of_nonneg_left hm ha using 1
  ring

theorem twoTables (d r : ℝ) :
    (25/16)*(r*(1+1/25)+(d-2*r)/5-d/5) = r := by ring

#print axioms translate
#print axioms reduced
#print axioms collapse
#print axioms zeroMass
#print axioms nonzeroMass
#print axioms groupBound
#print axioms secondMoment
#print axioms transfer
#print axioms weightedError
#print axioms twoTables

end BOC.HeightPlover
