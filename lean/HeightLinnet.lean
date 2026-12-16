import Mathlib

namespace BOC.HeightLinnet

open Polynomial

theorem swapContent (A B C D : ℤ[X]) :
    (A*B).content * (C*D).content = (A*D).content * (C*B).content := by
  simp only [content_mul]
  ring

theorem swapWeight (a b c d : ℝ) :
    a*b+c*d-(a*d+c*b) = (a-c)*(b-d) := by ring

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] [DecidableEq ι]

theorem pairMean (p : Ω → ℝ) (e : Ω → ι → ℝ)
    (h : ∀ i j, ∑ w, p w * (e w i * e w j) = if i = j then 1 else 0)
    (a c : ι → ℝ) :
    (∑ w, p w * ((∑ i, a i * e w i) * ∑ j, c j * e w j)) = ∑ i, a i * c i := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [show ∀ j w, p w * (a i * e w i * (c j * e w j)) =
    a i * c j * (p w * (e w i * e w j)) from fun _ _ => by ring]
  simp only [← Finset.mul_sum, h]
  simp

theorem crossSquare (a c : ι → ℝ) :
    (∑ i, ∑ j, ((a i * c j)^2 + a i * c j * (a j * c i) -
      (if i = j then 2 * (a i * c i)^2 else 0))) =
    (∑ i, (a i)^2) * (∑ j, (c j)^2) + (∑ i, a i*c i)^2 -
      2 * ∑ i, (a i*c i)^2 := by
  rw [sq (∑ i, a i*c i)]
  simp only [Finset.sum_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_pow]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem centeredProduct (x a c : ι → ℝ) :
    (∑ i, a i*x i) * (∑ j, c j*x j) - (∑ i, a i*c i) =
    ∑ i, ∑ j, a i*c j*(x i*x j - if i = j then 1 else 0) := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem variance (p : Ω → ℝ) (D : Ω → ι → ι → ℝ)
    (cov : ∀ i j k l, ∑ w, p w * (D w i j * D w k l) =
      (if i = k then if j = l then 1 else 0 else 0) +
      (if i = l then if j = k then 1 else 0 else 0) -
      (if i = j then if i = k then if i = l then 2 else 0 else 0 else 0))
    (a c : ι → ℝ) :
    (∑ w, p w * (∑ i, ∑ j, a i*c j*D w i j)^2) =
    (∑ i, (a i)^2) * (∑ j, (c j)^2) + (∑ i, a i*c i)^2 -
      2 * ∑ i, (a i*c i)^2 := by
  rw [← crossSquare]
  simp only [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp_rw [show ∀ k, (∑ w, ∑ l, p w*(a i*c j*D w i j*(a k*c l*D w k l))) =
    ∑ l, ∑ w, p w*(a i*c j*D w i j*(a k*c l*D w k l)) from fun _ => Finset.sum_comm]
  simp_rw [show ∀ k l w, p w*(a i*c j*D w i j*(a k*c l*D w k l)) =
    (a i*c j*(a k*c l))*(p w*(D w i j*D w k l)) from fun _ _ _ => by ring]
  simp only [← Finset.mul_sum, cov]
  by_cases hij : i = j
  · subst j
    simp [mul_add, mul_sub, mul_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  · simp [hij, mul_add, mul_ite, Finset.sum_add_distrib]

theorem commonShift (x y z : ℝ) :
    (x-y)*(x-z) = x^2-x*y-x*z+y*z := by ring

theorem oneShift (x y : ℝ) :
    (x-y)^2 = x^2+y^2-2*x*y := by ring

theorem mixture (p : Ω → ℝ) (hp : ∑ w, p w = 1) (x : Ω → ℝ) (m : ℝ)
    (hx : ∑ w, p w * x w = m) :
    (∑ w, p w * (x w-m)^2) = (∑ w, p w * (x w)^2) - m^2 := by
  simp_rw [show ∀ w, p w*(x w-m)^2 =
    p w*(x w)^2 - 2*m*(p w*x w)+m^2*p w from fun w => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hp, hx]
  ring

theorem margin {u m a : ℝ} (h : m - 1/2304 ≤ u) (k : |u-a| ≤ 1/4608) :
    m - 1/1152 + 1/4608 ≤ a := by linarith [(abs_le.mp k).2]

#print axioms swapContent
#print axioms swapWeight
#print axioms pairMean
#print axioms crossSquare
#print axioms centeredProduct
#print axioms variance
#print axioms commonShift
#print axioms oneShift
#print axioms mixture
#print axioms margin

end BOC.HeightLinnet
