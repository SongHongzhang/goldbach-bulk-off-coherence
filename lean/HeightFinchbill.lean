import Mathlib

namespace BOC.HeightFinchbill

open Finset

theorem massSplit (a b t u c : ℝ) (ht : 0 < t)
    (h : t*b ≤ c*u) (g : u ≤ a+b) : (t-c)*u ≤ t*a := by
  nlinarith

theorem many (a b n : ℝ) (h : 0 ≤ a) (ha : a ≤ n*b)
    : a^2 ≤ n*b*a := by nlinarith

theorem doubleCount {ι κ : Type*} (s : Finset ι) (v : Finset κ)
    (f : ι → κ → ℝ) (g : κ → ℝ) (a : ℝ)
    (h : ∀ i ∈ s, a ≤ ∑ j ∈ v, f i j)
    (b : ∀ j ∈ v, ∑ i ∈ s, f i j ≤ g j) :
    (s.card : ℝ)*a ≤ ∑ j ∈ v, g j := by
  calc
    _ = ∑ _i ∈ s, a := by simp
    _ ≤ ∑ i ∈ s, ∑ j ∈ v, f i j := sum_le_sum h
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum b

theorem distinct (n r : ℕ) (h : r ≤ n) :
    (n-r)^r ≤ n.choose r * r.factorial := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.factorial_succ, ← mul_assoc, ← Nat.add_one_mul_choose_eq,
        Nat.succ_sub_succ_eq_sub, pow_succ']
      rw [mul_assoc]
      exact Nat.mul_le_mul (by omega) (ih n (by omega))

theorem probability (p a b c : ℝ) (ha : 0 < a)
    (h : p * a ≤ b*c) : p ≤ b*c/a := (le_div_iff₀ ha).mpr h

#print axioms massSplit
#print axioms many
#print axioms doubleCount
#print axioms distinct
#print axioms probability

end BOC.HeightFinchbill
