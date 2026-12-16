import Mathlib

namespace BOC.HeightGull

open Finset

theorem isolated (x x' k : ℕ) (ha : 0 < k → x = x') (f : ℕ → ℕ)
    (hf : f 0 = 0) : x * f k = x' * f k := by
  by_cases h : k = 0
  · simp [h,hf]
  · rw [ha (Nat.pos_of_ne_zero h)]

theorem mixed {ι : Type*} (s : Finset ι) (x y k : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < k i → x i = y i)
    (f : ι → ℕ → ℕ) (hf : ∀ i ∈ s, f i 0 = 0) :
    ∑ i ∈ s, x i * f i (k i) = ∑ i ∈ s, y i * f i (k i) := by
  exact sum_congr rfl fun i hi => isolated _ _ _ (ha i hi) _ (hf i hi)

theorem cover (m r d p : ℕ) (h : 1 < d) (hm : d ∣ m) (hr : d ∣ r)
    (hp : Nat.Prime p) (hpm : m < p) (hm0 : 0 < m) : r ≠ p := by
  rintro rfl
  rcases (Nat.dvd_prime hp).mp hr with he | he
  · omega
  · have := Nat.le_of_dvd hm0 hm
    omega

theorem matching (e f a t : ℝ) (ha : 1 ≤ a)
    (hf : 0 ≤ f) (h : |f/a-e| ≤ t) : e - f ≤ t := by
  have he : f/a ≤ f := div_le_self hf ha
  linarith [(abs_le.mp h).1]

theorem roundBudget (v b t : ℝ) (ht : 0 < t) (hv : v < t^2*b) :
    v/t^2 < b := by
  rw [div_lt_iff₀ (sq_pos_of_pos ht)]
  linarith

theorem minorTransfer (r a m e r' a' m' e' j j' d u : ℝ)
    (hj : j = r-a-m-e) (hj' : j' = r'-a'-m'-e')
    (hc : r' = r-d) (ha : a' = a)
    (hm : |m'-m| ≤ u) (he : |e'-e| ≤ u) :
    |j'-j+d| ≤ 2*u := by
  rw [abs_le] at hm he ⊢
  constructor <;> linarith

theorem majorError (x y : ℂ) (z : ℝ) (h : ‖x-y‖ ≤ z) :
    ‖x^2-y^2‖ ≤ z*(‖x‖+‖y‖) := by
  rw [sq_sub_sq, norm_mul]
  rw [mul_comm]
  exact mul_le_mul h (norm_add_le x y) (norm_nonneg _) (le_trans (norm_nonneg _) h)

theorem separation (j j' d u B : ℝ) (hj : |j| ≤ u)
    (hs : |j'-j+d| ≤ 2*u) (hd : B+3*u < d) : j' < -B := by
  linarith [(abs_le.mp hs).2, (abs_le.mp hj).2]

theorem rotate (A L g B c r z d : ℝ) :
    (B*(A-g)*c-g*r+(g-A+L)*z - (B*(L-g)*c-g*r+(g+A-L)*z)) -
    (B*(A-g)*(c-d)-g*r+(g-A+L)*z -
      (B*(L-g)*(c-d)-g*r+(g+A-L)*z)) = B*(A-L)*d := by ring

theorem energy (x y H h n : ℝ)
    (hu : 0 ≤ y) (hh : 0 ≤ h) (hn : 0 ≤ n)
    (hx : x ≤ n*h) (hy : y ≤ n*h^3/H^2) :
    x*y ≤ (n*h^2/H)^2 := by
  calc
    _ ≤ n*h*(n*h^3/H^2) := mul_le_mul hx hy hu (by positivity)
    _ = _ := by ring

#print axioms isolated
#print axioms mixed
#print axioms cover
#print axioms matching
#print axioms roundBudget
#print axioms minorTransfer
#print axioms majorError
#print axioms separation
#print axioms rotate
#print axioms energy

end BOC.HeightGull
