import Mathlib
namespace BOC.HeightKagu
open Finset

theorem offDiag (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ s, ∑ q ∈ s, if q = p then (0:ℝ) else f p*f q) =
      (∑ p ∈ s, f p)^2 - ∑ p ∈ s, (f p)^2 := by
  rw [sq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have e : (∑ q ∈ s, if q = p then (0:ℝ) else f p*f q) =
      ∑ q ∈ s, (f p*f q - if q=p then f p*f q else 0) := by
    refine sum_congr rfl fun q _ => ?_
    split <;> simp
  rw [e, sum_sub_distrib, ← mul_sum]
  simp [hp, sq]

theorem tripleLimit (n R p q r : ℕ) (b : n < R^3)
    (hp : R ≤ p) (hq : R ≤ q) (hr : R ≤ r) : n < p*q*r := by
  apply lt_of_lt_of_le b
  rw [pow_succ,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr

theorem factors (s : Finset ℕ) (w : ℕ → ℝ) (t : ℝ)
    (h : ∀ i ∈ s, t ≤ w i) :
    (s.card:ℝ)*t ≤ ∑ i ∈ s, w i := by
  simpa using sum_le_sum (s:=s) (f:=fun _ => t) (g:=w) h

theorem centered (m x y : ℝ) :
    (x-m)^2 = (x-y)^2 + 2*(y-m)*(x-y)+(y-m)^2 := by ring

theorem variance (p : ℝ) : p*(1-p)^2+(1-p)*p^2=p*(1-p) := by ring

theorem clipped (k : ℝ) (h : 0 ≤ k) : |max (k-1) 0-k| ≤ 1 := by
  rw [abs_le]
  rcases le_total (k-1) 0 with e|e
  · rw [max_eq_right e]; constructor <;> linarith
  · rw [max_eq_left e]; constructor <;> linarith

theorem decomposition (x l H m a : ℝ) :
    x*l-a-H*m = (x-m)*H+x*(l-H)-a := by ring

theorem signed (s : Finset ℕ) (w f g : ℕ → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, |w i| ≤ f i) :
    |(∑ i ∈ s, w i*g i) - c*∑ i ∈ s, w i| ≤
      ∑ i ∈ s, f i*|g i-c| := by
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm c, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

#print axioms offDiag
#print axioms tripleLimit
#print axioms factors
#print axioms centered
#print axioms variance
#print axioms clipped
#print axioms decomposition
#print axioms signed
end BOC.HeightKagu
