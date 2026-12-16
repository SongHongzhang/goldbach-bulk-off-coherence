import Mathlib
namespace BOC.HeightWaxwing
open Finset

theorem correlation {ι : Type*} (s : Finset ι) (p : ι → ℝ) (z : ι → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hu : ∀ i ∈ s, ‖z i‖=1)
    (h : ∑ i ∈ s, p i=1) : ‖∑ i ∈ s, (p i:ℂ)*z i‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  rw [← h]
  apply sum_le_sum
  intro i hi
  rw [norm_mul, hu i hi, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i hi)]

theorem anchor {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h : ∑ i ∈ s, p i=1) : ∃ i ∈ s, 1 ≤ (s.card:ℝ) * p i := by
  have v : s.Nonempty := by
    by_contra! g
    simp [g] at h
  by_contra! u
  have e := sum_lt_sum_of_nonempty v u
  rw [← mul_sum, h, mul_one, sum_const, nsmul_eq_mul, mul_one] at e
  exact lt_irrefl _ e

theorem positive {ι : Type*} (s : Finset ι) (p f : ι → ℝ)
    (i : ι) (hi : i ∈ s) (hp : ∀ k ∈ s, 0 ≤ p k) (hf : ∀ k ∈ s, 0 ≤ f k) :
    p i*f i ≤ ∑ k ∈ s, p k*f k :=
  single_le_sum (f := fun k => p k*f k) (fun k hk => mul_nonneg (hp k hk) (hf k hk)) hi

theorem diag (l : ℝ) (h : 0 < l) : (l+1)^2/l-(l+1)=1+1/l := by
  field_simp
  ring

theorem slope (j l : ℕ) (h : j ≤ l) (x : ℝ) (hx : 0 < x) :
    (l+1-j:ℝ)*(j.factorial:ℝ)/x^j ≤
      ((l-j:ℕ)+1:ℝ)*(l.factorial:ℝ)/x^l*(x^(l-j)/(l-j).factorial) := by
  rw [Nat.cast_sub h]
  have v : (j.factorial:ℝ)*((l-j).factorial:ℝ) ≤ (l.factorial:ℝ) := by
    have g : j.factorial * (l-j).factorial ≤ l.factorial := by
      calc
        _ ≤ l.choose j * (j.factorial * (l-j).factorial) := Nat.le_mul_of_pos_left _ (Nat.choose_pos h)
        _ = _ := by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial h]
    exact_mod_cast g
  have e : (l:ℝ)+1-j = l-j+1 := by ring
  have a : (0:ℝ) ≤ l-j+1 := by linarith [show (j:ℝ) ≤ l by exact_mod_cast h]
  rw [e]
  field_simp
  rw [show x^l=x^j*x^(l-j) by rw [← pow_add,Nat.add_sub_of_le h]]
  nlinarith [mul_le_mul_of_nonneg_right v (show 0 ≤ ((l:ℝ)-j+1)*x^j*x^(l-j) by positivity)]

theorem signal (E r C : ℝ) (h : 1 ≤ C*E+r) (hr : r ≤ 1/2) :
    1/2 ≤ C*E := by linarith

#print axioms correlation
#print axioms anchor
#print axioms positive
#print axioms diag
#print axioms slope
#print axioms signal
end BOC.HeightWaxwing
