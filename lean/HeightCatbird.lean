import Mathlib

namespace BOC.HeightCatbird
open Finset

theorem modThree (a d : ℤ) (ha : a%3 ≠ 0) (hd : d%3 ≠ 0) :
    (a+d)%3 = 0 ∨ (a-d)%3 = 0 := by
  have h₁ : a%3 = 1 ∨ a%3 = 2 := by omega
  have h₂ : d%3 = 1 ∨ d%3 = 2 := by omega
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> omega

theorem frac (p t : ℝ) (hp : 3 ≤ p) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1/(p-1) ≤ 1/(p-2+t) ∧ 1/(p-2+t) ≤ 2/(p-1) := by
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [div_le_div_iff₀ (by linarith : 0 < p-2+t) (by linarith : 0 < p-1)]
    linarith

theorem sharper (p : ℝ) (hp : 3 ≤ p) :
    1-1/(p-2) ≥ 1-2/(p-1) := by
  have h := (frac p 0 hp le_rfl (by norm_num)).2
  simp only [add_zero] at h
  linarith

theorem unionStep (x y z : ℝ) (hy : x ≤ y)
    (h : z ≤ 1) :
    1-(1-x)*(1-z) ≤ 1-(1-y)*(1-z) := by nlinarith

theorem weightedStep (s : Finset ℕ) (x y w : ℕ → ℝ) (b : ℝ)
    (h : ∀ i ∈ s, |w i| ≤ b) :
    |∑ i ∈ s, w i * (x i-y i)| ≤ b * ∑ i ∈ s, |x i-y i| := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

theorem split (n m a b : ℝ) :
    n*a-m*b = (n-m)*a + m*(a-b) := by ring

theorem counts (p q a b : ℤ) :
    (p+q)-2*(p-a+b) = -(p-q)+2*(a-b) := by ring

theorem branches (p q a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2*(a+b) < p-q → 2*(p-a+b) > p+q) ∧
    (2*(a+b) < q-p → 2*(p-a+b) < p+q) := by omega

theorem recombine (v a b : ℝ) :
    4*a + 2*(v+2*b) = 2*v + 4*(a+b) := by ring

theorem transfer (Q n m e : ℝ) (h : Q = 2*n+4*m) :
    Q ≤ 2*n+4*e ↔ m ≤ e := by constructor <;> intro <;> linarith

#print axioms modThree
#print axioms frac
#print axioms sharper
#print axioms unionStep
#print axioms weightedStep
#print axioms split
#print axioms counts
#print axioms branches
#print axioms recombine
#print axioms transfer

end BOC.HeightCatbird
