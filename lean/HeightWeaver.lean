import Mathlib
namespace BOC.HeightWeaver

theorem balance (p : ℝ) (hp : 1 < p) : 1/p + (1-1/p)*(-1/(p-1)) = 0 := by
  have a : p ≠ 0 := by linarith
  have b : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem floorError (k l : ℕ) (hl : 0 < l) :
    (l:ℤ)*(k/l : ℕ) - k = -(k%l : ℕ) ∧
    |(l:ℤ)*(k/l : ℕ) - k| < (l:ℤ) := by
  have h : (k%l:ℤ) + (l:ℤ)*(k/l:ℕ) = (k:ℤ) := by
    exact_mod_cast Nat.mod_add_div k l
  have r := Nat.mod_lt k hl
  rw [abs_lt]
  omega

theorem productCost (p : ℝ) (hp : 1 < p) :
    (p+1)/(p-1) ≤ (p/(p-1))^2 := by
  have hd : 0 < p-1 := by linarith
  field_simp
  nlinarith

theorem orderBound (d a g D : ℕ) (h : d ∣ a*g*D) (ha : 0 < a)
    (hg : 0 < g) (hD : 0 < D) : d ≤ a*g*D := Nat.le_of_dvd (by positivity) h

theorem rowSum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ s, (2+2*x i) = 2*(s.card:ℝ)+2*∑ i ∈ s, x i := by
  simp [Finset.sum_add_distrib, Finset.sum_mul, mul_comm]

theorem value (n r : ℝ) : (n-r) + r/2 = n-r/2 := by ring

theorem normBudget (k n m r e : ℝ) :
    2*k*(n-m) + 4*k*r + 2*k*(m-r) + 2*k*e =
    2*k*(n+r+e) := by ring

theorem realTail (u : ℝ) (hu : -(1/2) ≤ u) :
    1/(1+u) ≤ 1-u+2*u^2 := by
  rw [div_le_iff₀ (by linarith : 0 < 1+u)]
  nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1+2*u by linarith)]

#print axioms balance
#print axioms floorError
#print axioms productCost
#print axioms orderBound
#print axioms rowSum
#print axioms value
#print axioms normBudget
#print axioms realTail
end BOC.HeightWeaver
