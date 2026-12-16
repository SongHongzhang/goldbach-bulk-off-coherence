import Mathlib

namespace BOC.HeightStilt

theorem rootRange (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) (he : r^2=1-x) :
    0 ≤ 1-r ∧ 1-r ≤ x := by
  have h : r ≤ 1 := by nlinarith
  constructor <;> nlinarith

theorem rootSquare (x r q : ℝ) (he : r^2=1-x) (hq : q=1-r) :
    (1-q)^2 = 1-x := by rw [hq]; ring_nf; linarith

theorem conditional (a t x y : ℝ) (h : a^2*t=1) :
    (1-a^2)*x + a^2*(x-t*y)=x-y := by linear_combination -y*h

theorem coefficient (a t x y : ℝ) (h : a^2*t=1) :
    x-a*t*y*a=x-y := by linear_combination -y*h

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem adjoint (M : ι → ι → ℝ) (A C : ι → ℝ)
    (hs : ∀ i j, M i j = M j i) :
    (∑ i, (∑ j, M i j*A j)*(∑ k, M i k*C k)) =
      ∑ j, A j * ∑ i, M j i * ∑ k, M i k * C k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem condIndependent (p f h : Ω → ℝ) :
    (∑ x, ∑ y, p x*p y*(f x*h y)) =
      (∑ x, p x*f x)*(∑ y, p y*h y) := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem positive (p : ι → ℝ) (f : Ω → ℝ) (K : ι → Ω → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ ∑ i, p i * ∑ x, ∑ y, K i x*K i y*(f x*f y) := by
  apply Finset.sum_nonneg
  intro i _
  rw [condIndependent]
  exact mul_nonneg (hp i) (mul_self_nonneg _)

theorem polar (x y : ℝ) :
    x*y=((x+y)/2)^2-((x-y)/2)^2 := by ring

theorem twice (x y z : ℝ) :
    x*y - (x-z)*(y-z) = z*(x+y)-z^2 := by ring

#print axioms rootRange
#print axioms rootSquare
#print axioms conditional
#print axioms coefficient
#print axioms adjoint
#print axioms condIndependent
#print axioms positive
#print axioms polar
#print axioms twice

end BOC.HeightStilt
