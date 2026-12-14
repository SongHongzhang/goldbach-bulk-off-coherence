import Mathlib

namespace BOC.BlockSieve
open Finset

theorem gram {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ι → ℝ)
    {K : ℝ} (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ b i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, b i j = b j i)
    (hr : ∀ i ∈ s, ∑ j ∈ s, b i j ≤ K) :
    (∑ i ∈ s, ∑ j ∈ s, b i j * (a i * a j)) ≤ K * ∑ i ∈ s, a i ^ 2 := by
  have h : (∑ i ∈ s, ∑ j ∈ s, b i j * a i ^ 2) ≤ K * ∑ i ∈ s, a i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have g : (∑ i ∈ s, ∑ j ∈ s, b i j * a j ^ 2) ≤ K * ∑ i ∈ s, a i ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hs j hj i hi]
  have e : (∑ i ∈ s, ∑ j ∈ s, b i j * (a i * a j)) ≤
      ((∑ i ∈ s, ∑ j ∈ s, b i j * a i ^ 2) +
        (∑ i ∈ s, ∑ j ∈ s, b i j * a j ^ 2)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    simp only [sum_mul, ← sum_add_distrib]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => by
      nlinarith only [mul_nonneg (hn i hi j hj) (sq_nonneg (a i-a j))]
  linarith only [e, g, h]

theorem order {d a b r : ℕ} (hd : d ≤ a*b) (ha : a ≤ r^10)
    (hb : b ≤ r^10) : d ≤ r^20 := by
  calc
    d ≤ r^10*r^10 := hd.trans (Nat.mul_le_mul ha hb)
    _ = _ := by ring

theorem transfer {ι : Type*} (s : Finset ι) (a f : ι → ℝ)
    {x y t : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (hf : ∀ i ∈ s, |f i| ≤ t)
    (he : x - y = ∑ i ∈ s, a i * f i) :
    x ≤ y + (∑ i ∈ s, a i) * t := by
  rw [← sub_le_iff_le_add', he, sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hf i hi)) (ha i hi)

theorem delay (p : ℕ → ℝ) (m l : ℕ) {a b q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (hs : a*q^l+b ≤ q^(m+l))
    (hi : ∀ i, i < m+l → p i ≤ q^i)
    (hp : ∀ i, p (i+(m+l)) ≤ a * p (i+l) + b * p i)
    (hm : 0 < m) (k : ℕ) : p k ≤ q^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < m+l
    · exact hi k hk
    let i := k-(m+l)
    have he : k = i+(m+l) := by unfold i; omega
    have h₁ := ih (i+l) (by omega)
    have h₂ := ih i (by omega)
    calc
      p k = p (i+(m+l)) := by rw [← he]
      _ ≤ a * p (i+l) + b * p i := hp i
      _ ≤ a * q^(i+l) + b * q^i := add_le_add
        (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
      _ = (a*q^l+b)*q^i := by rw [pow_add]; ring
      _ ≤ q^(m+l)*q^i := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = q^k := by rw [← pow_add, Nat.add_comm, ← he]

end BOC.BlockSieve
#print axioms BOC.BlockSieve.gram
#print axioms BOC.BlockSieve.order
#print axioms BOC.BlockSieve.transfer
#print axioms BOC.BlockSieve.delay
