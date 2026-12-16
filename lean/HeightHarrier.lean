import Mathlib

namespace BOC.HeightHarrier

open Finset

theorem primeEntry (p : ℕ) (hp : p.Prime) :
    ((2 : ZMod p)^p - 2).val = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [ZMod.pow_card, sub_self, ZMod.val_zero]

theorem orderTransfer (p k d : ℤ) (h : d ∣ p-1) (h' : d ∣ p*k-1) :
    d ∣ k-1 := by
  have h₁ := dvd_sub h' (dvd_mul_of_dvd_left h k)
  convert h₁ using 1
  ring

theorem firstStep (k d : ℕ) (hk : 1 < k) (hd : d ∣ k-1) :
    d+1 ≤ k := by
  have := Nat.le_of_dvd (by omega : 0 < k-1) hd
  omega

theorem localLoss (b r z c : ℝ) (hr : 0 < r) (hz : 0 < z)
    (h : z ≤ r-c*b) : c*b/r ≤ Real.log r - Real.log z := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hz hr)
  rw [Real.log_div hz.ne' hr.ne'] at h₁
  have h₂ : z/r + c*b/r ≤ 1 := by
    rw [← add_div, div_le_iff₀ hr]
    linarith
  linarith

theorem totalLoss {ι : Type*} (s : Finset ι) (b z : ι → ℝ) (r c L : ℝ)
    (h : ∀ i ∈ s, c*b i/r ≤ L-z i) :
    c*(∑ i ∈ s, b i)/r ≤ ∑ i ∈ s, (L-z i) := by
  rw [mul_sum, sum_div]
  exact sum_le_sum h

theorem readRows (m z l : ℝ) (hl : 1 < l) :
    (m-((m-z)+z/l))/(1-1/l) = z := by
  have h : 0 < l := by linarith
  have h₁ : 1-1/l ≠ 0 := sub_ne_zero.mpr (by
    exact ne_of_gt ((div_lt_iff₀ h).mpr (by linarith)))
  rw [div_eq_iff h₁]
  ring

theorem injectionBudget {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (e : Finset κ) (f : ι → κ) (hf : Function.Injective f) :
    (s.filter fun i => f i ∈ e).card ≤ e.card := by
  rw [← card_image_of_injective _ hf]
  exact card_le_card (by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2)

theorem missing (x a b : ℝ) (hx : x = 0 ∨ x = 1)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : x ≤ a) (h' : a ≤ b) : b*(1-x) = (a-x)+(b-a) := by
  rcases hx with rfl|rfl <;> rcases ha with rfl|rfl <;>
    rcases hb with rfl|rfl <;> norm_num at *

theorem centre (u v e f t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : u ≤ t) (hf : v ≤ t) : |(e+u-(f+v))-(e-f)| ≤ t := by
  rw [abs_le]
  constructor <;> linarith

theorem margin (j v u m : ℝ) (hj : |j-(v-m)| ≤ 1/4608)
    (hu : |u-v| ≤ 1/4608) (h : m-1/2304 ≤ u) : -(1/1152) ≤ j := by
  linarith [(abs_le.mp hj).1,(abs_le.mp hu).2]

#print axioms primeEntry
#print axioms orderTransfer
#print axioms firstStep
#print axioms localLoss
#print axioms totalLoss
#print axioms readRows
#print axioms injectionBudget
#print axioms missing
#print axioms centre
#print axioms margin

end BOC.HeightHarrier
