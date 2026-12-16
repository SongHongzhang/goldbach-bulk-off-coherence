import Mathlib
namespace BOC.HeightLorikeet
open Finset

theorem descent (F : ℕ → ℝ) (c D : ℝ) (N : ℕ)
    (base : ∀ n < N, Even n → -c*(n:ℝ)-D ≤ F n)
    (step : ∀ n ≥ N, Even n → ∃ m < n, Even m ∧
      -c*((n:ℝ)-m) ≤ F n-F m) :
    ∀ n : ℕ, Even n → -c*(n:ℝ)-D ≤ F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn' : n < N
    · exact base n hn' hn
    obtain ⟨m, hm, he, ht⟩ := step n (by omega) hn
    linarith [ih m hm he]

theorem same (p n m : ℕ) (h : n ≡ m [MOD p]) (t : ℕ) :
    p ∣ n+t ↔ p ∣ m+t := by
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun a => (h.add_right t).symm.trans a, fun a => (h.add_right t).trans a⟩

theorem chooseStep (a b c : ℝ) (h : |a-b| ≤ c) :
    a ≤ b+c ∧ b ≤ a+c := by
  obtain ⟨l,r⟩ := abs_le.mp h
  constructor <;> linarith

theorem mass {ι : Type*} (s : Finset ι) (g : ι → ℝ) (B : ℝ)
    (h : ∑ i ∈ s, g i < s.card * B) : ∃ i ∈ s, g i < B := by
  by_contra! ht
  have := sum_le_sum ht
  rw [sum_const, nsmul_eq_mul] at this
  exact (not_lt_of_ge this) h

theorem mainDiff (n m a b : ℝ) : n*a-m*b = (n-m)*a+m*(a-b) := by ring

theorem budget (n m s : ℝ) (h : n-m=s) (u v a b e : ℝ)
    (ht : s*a-s/2304 ≤ u-v)
    (he : |m*(a-b)| ≤ e*s) : -(1/2304+e)*s ≤ (u-n*a)-(v-m*b) := by
  rw [← h] at ht he ⊢
  linarith [(abs_le.mp he).2]

theorem joint (a b c d : ℝ) (h : a+b=c+d) : a-c=d-b := by linarith

theorem leftOver (h k : ℝ) (hk : 1 ≤ k) (hh : 0 ≤ h) :
    h/(k+1) ≤ h/k :=
  div_le_div_of_nonneg_left hh (by linarith) (by linarith)

#print axioms descent
#print axioms same
#print axioms chooseStep
#print axioms mass
#print axioms mainDiff
#print axioms budget
#print axioms joint
#print axioms leftOver
end BOC.HeightLorikeet
