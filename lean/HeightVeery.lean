import Mathlib

namespace BOC.HeightVeery

theorem bridge (r s : ℝ) (hr : r^2+s^2=1) (x y : ℝ) :
    (r*x+s*y)^2+(s*x-r*y)^2=x^2+y^2 := by
  linear_combination (x^2+y^2)*hr

theorem spectrum (p t : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 2) :
    0 ≤ 1-(1-t*p)^2 ∧ 1-(1-t*p)^2 ≤ 2*t*p := by
  have h : 0 ≤ t*p := by positivity
  constructor
  · nlinarith [show 0 ≤ (t*p)*(2-t*p) from
      mul_nonneg h (by nlinarith)]
  · nlinarith [sq_nonneg (t*p)]

theorem residual (a r f : ℝ) :
    f-a*(a*r)-a*(a*r)+a*a*r=f-a^2*r := by ring

theorem difference (q r t : ℝ) :
    2*(1-q)-2*(t-q*r)=2*(1-t)-2*q*(1-r) := by ring

theorem calibrate (q t x y : ℝ) (h : q*t=1) :
    (1-q)*x + q*(x-t*y)=x-y := by linear_combination -y*h

theorem unchanged (q u v : ℝ) (h : u + v = 1) :
    1-q+q*u+q*v=1 := by linear_combination q*h

theorem splitCost (a b : ℝ) : 2*|a*b| ≤ a^2+b^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b]

variable {ι : Type*} [Fintype ι]

theorem rowCost (M : ι → ι → ℝ) (B : ℝ) (x : ι → ℝ)
    (hs : ∀ i j, M i j = M j i) (h : ∀ i, ∑ j, |M i j| ≤ B) :
    (∑ i, ∑ j, M i j * (x i * x j)) ≤ B * ∑ i, (x i)^2 := by
  have hx : (∑ i, ∑ j, |M i j| *(x i)^2) ≤ B * ∑ i, (x i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  have he : (∑ i, ∑ j, |M i j| *(x j)^2) =
      (∑ i, ∑ j, |M i j| *(x i)^2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hs j i]
  suffices h' : 2*(∑ i, ∑ j, M i j * (x i * x j)) ≤
      (∑ i, ∑ j, |M i j| *(x i)^2) + ∑ i, ∑ j, |M i j| *(x j)^2 by linarith
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hb := le_abs_self (M i j * (x i*x j))
  rw [abs_mul] at hb
  linarith [mul_le_mul_of_nonneg_left (splitCost (x i) (x j)) (abs_nonneg (M i j))]

#print axioms bridge
#print axioms spectrum
#print axioms residual
#print axioms difference
#print axioms calibrate
#print axioms unchanged
#print axioms splitCost
#print axioms rowCost

end BOC.HeightVeery
