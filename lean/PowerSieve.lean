import Mathlib

namespace BOC.PowerSieve

open Finset

theorem factor {p x : ℝ} (hp : 2 < p)
    (hx : x = -1 ∨ x = 1/(p-1)) :
    x^2 = 1/(p-1) - (p-2)/(p-1)*x := by
  have h : 0 < p-1 := by linarith
  rcases hx with rfl | rfl <;> field_simp <;> ring

theorem splitOrder {a b d r : ℕ} (h : d ≤ a*b)
    (ha : a ≤ r^5) (hb : b ≤ r^5) : d ≤ r^10 := by
  have e : r^5 * r^5 = r^10 := by ring
  exact h.trans (e ▸ Nat.mul_le_mul ha hb : a*b ≤ r^10)

theorem losses {ι : Type*} (s : Finset ι)
    (data : ι → ℝ) (w : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ w i)
    (hd : ∀ i ∈ s, 0 ≤ data i) {u : ℝ} (hu : 0 < u) :
    (∑ i ∈ s with u < data i, w i) ≤
      (∑ i ∈ s, w i * data i) / u := by
  rw [le_div_iff₀ hu, sum_mul, sum_filter]
  apply sum_le_sum
  intro i hi
  split
  · exact mul_le_mul_of_nonneg_left (by assumption : u < data i).le (h i hi)
  · exact mul_nonneg (h i hi) (hd i hi)

theorem sieve {ι : Type*} (s : Finset ι) (v f : ι → ℝ)
    {g : ℝ} (hg : 0 < g) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hv : ∀ i ∈ s, g ≤ v i) :
    ∑ i ∈ s, f i ≤ (∑ i ∈ s, f i * v i ^ 2) / g^2 := by
  rw [le_div_iff₀ (by positivity : 0 < g^2), sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hg.le (hv i hi) 2) (hf i hi)

theorem rowBound {ι : Type*} (s : Finset ι) (a v : ι → ℝ)
    {l x b : ℝ} {k : ℕ} (hx : 0 < |x|)
    (hn : ∀ i ∈ s, 0 ≤ a i) (hm : ∀ i ∈ s, |v i| ≤ |x|)
    (he : ∑ i ∈ s, a i * v i = l^k * x)
    (hb : ∑ i ∈ s, a i ≤ b) : |l|^k ≤ b := by
  apply le_of_mul_le_mul_right _ hx
  calc
    _ = |∑ i ∈ s, a i * v i| := by rw [he, abs_mul, abs_pow]
    _ ≤ ∑ i ∈ s, |a i * v i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, a i * |x| := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hn i hi)]
      exact mul_le_mul_of_nonneg_left (hm i hi) (hn i hi)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hb hx.le

end BOC.PowerSieve
#print axioms BOC.PowerSieve.factor
#print axioms BOC.PowerSieve.splitOrder
#print axioms BOC.PowerSieve.losses
#print axioms BOC.PowerSieve.sieve
#print axioms BOC.PowerSieve.rowBound
