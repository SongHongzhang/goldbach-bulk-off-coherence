import Mathlib

namespace BOC.AxisMove

open Finset

theorem variance {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, |f i|)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |f i|)
  simpa only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] using h

theorem removal (x y : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : x*y = 0) : (x+y)^2 - x^2 = y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num at *

theorem partition (s : Finset ℕ) (u : ℕ → ℝ) (f : ℕ → ℝ) :
    (∑ i ∈ s, (1+u i)*f i) + (∑ i ∈ s, (1-u i)*f i) =
      2*∑ i ∈ s, f i := by
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem sparse (x y c e : ℝ) (he : 0 ≤ e) (h : |c| ≤ e) :
    |2*x*c*y| ≤ e*(x^2+y^2) := by
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ 2*|x| *e*|y| := by gcongr
    _ ≤ _ := by
      have hxy : 2*|x| *|y| ≤ x^2+y^2 := by
        nlinarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
      nlinarith [mul_le_mul_of_nonneg_left hxy he]

theorem transport {α : Type*} (p q : α → ℝ) (a b : α) (r ε : ℝ)
    (ha : p a ≤ p b) (hb : q b ≤ q a)
    (h₁ : |q a - p a - r| ≤ ε) (h₂ : |q b - p b - r| ≤ ε) :
    |q b - p a - r| ≤ ε := by
  rw [abs_le] at *
  constructor <;> linarith

theorem twoSides (m x y z e t : ℝ) (he : |x-m-t| ≤ e)
    (hf : |y-m+t| ≤ e) (h : z = x-y) :
    |z-2*t| ≤ 2*e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem upper (m s k r e : ℝ) (hm : 0 ≤ m)
    (h : |m - (s*k-2*r)| ≤ e) : 2*r ≤ s*k+e := by
  rw [abs_le] at h
  linarith

end BOC.AxisMove
#print axioms BOC.AxisMove.variance
#print axioms BOC.AxisMove.removal
#print axioms BOC.AxisMove.partition
#print axioms BOC.AxisMove.sparse
#print axioms BOC.AxisMove.transport
#print axioms BOC.AxisMove.twoSides
#print axioms BOC.AxisMove.upper
