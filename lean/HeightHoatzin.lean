import Mathlib
namespace BOC.HeightHoatzin
open Finset

theorem entered (k L a b c : ℝ) (h : 1 ≤ k) :
    k*a+b + (max ((k+1)-1) 0*L-max (k-1) 0*(L+c)) =
      (L+c+b) - k*(c-a) := by
  rw [max_eq_left (by linarith : 0 ≤ k+1-1), max_eq_left (by linarith : 0 ≤ k-1)]
  ring

theorem first (L c : ℝ) :
    max ((0:ℝ)+1-1) 0*L-max ((0:ℝ)-1) 0*(L+c) = 0 := by norm_num

theorem corrections (k a b c d L : ℝ) :
    (L+c+b)-k*(c-a) = (L+c+b+d)-(d+k*(c-a)) := by ring

theorem family (s : Finset ℕ) (a : ℝ) (b : ℕ → ℝ) :
    (∑ i ∈ s, (a+b i)) = s.card*a+∑ i ∈ s, b i := by
  simp [sum_add_distrib]

theorem oldPair (p q t : ℕ) (hp : 1 < p) (hq : 1 < q) (h : p*q = t) :
    p < t ∧ q < t := by
  subst t
  exact ⟨by simpa using Nat.mul_lt_mul_of_pos_left hq (by omega : 0 < p),
         by simpa using Nat.mul_lt_mul_of_pos_right hp (by omega : 0 < q)⟩

theorem trim (k Y S F G : ℝ) (h : F + (1-k)*Y = G + S) :
    F = G + S + (k-1)*Y := by linarith

theorem testing (s : Finset ℕ) (a b : ℕ → ℝ) (h : ∀ i ∈ s, |a i| ≤ 1) :
    |∑ i ∈ s, a i*b i| ≤ ∑ i ∈ s, |b i| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h i hi)

theorem integration (m : ℕ) (a z : ℕ → ℝ) :
    (∑ i ∈ range m, (a i-a (i+1))*z i) =
    a 0*z 0 - a m*z m + ∑ i ∈ range m, a (i+1)*(z (i+1)-z i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, sum_range_succ]; ring

#print axioms entered
#print axioms first
#print axioms corrections
#print axioms family
#print axioms oldPair
#print axioms trim
#print axioms testing
#print axioms integration
end BOC.HeightHoatzin
