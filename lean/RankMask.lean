import Mathlib

noncomputable section
namespace BOC.RankMask
open Finset

theorem unique {x y a b : ℕ} (hx : x.Coprime y) (ha : a.Coprime b)
    (hy : 0 < y) (h : x*b=a*y) : x=a ∧ y=b := by
  have h1 : b ∣ y := ha.symm.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_left _ _)
  have h2 : y ∣ b := hx.symm.dvd_of_dvd_mul_left (by rw [h]; exact dvd_mul_left _ _)
  have he := Nat.dvd_antisymm h2 h1
  subst b
  exact ⟨Nat.eq_of_mul_eq_mul_right hy h, rfl⟩

theorem trace {ι : Type*} (s : Finset ι) (b : ι → ℂ) (t : ι → ℝ)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ t i) :
    ‖∑ i ∈ s, b i‖^2 ≤ (s.card:ℝ)*∑ i ∈ s, (t i)^2 := by
  have h := (norm_sum_le s b).trans (sum_le_sum hb)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) t

theorem subsample {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (m : ι → κ → ℝ) (a : κ → ℝ)
    (hm : ∀ j ∈ u, 4*(∑ i ∈ s, m i j) = (s.card : ℝ)) :
    4*(∑ i ∈ s, ∑ j ∈ u, m i j*a j) = (s.card:ℝ)*(∑ j ∈ u, a j) := by
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← sum_mul, ← mul_assoc, hm j hj]

theorem cut {ι : Type*} (s : Finset ι) (b : ι → ℂ) (e : ι → ℝ)
    (S : ℂ) (r E : ℝ) (hc : 0 < (s.card:ℝ))
    (hb : ∀ i ∈ s, ‖b i‖^2 ≤ r*e i)
    (hs : 4 * ‖∑ i ∈ s, b i‖ = (s.card:ℝ)*‖S‖)
    (he : 4*(∑ i ∈ s, e i) = (s.card:ℝ)*E) :
    ‖S‖^2 ≤ 4*r*E := by
  have h := (trace s b (fun i => ‖b i‖) (fun _ _ => le_rfl)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum hb) hc.le)
  rw [← mul_sum] at h
  have h1 := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 16)
  apply le_of_mul_le_mul_left _ (pow_pos hc 2)
  rw [← mul_pow, ← hs]
  rw [show (s.card:ℝ)^2*(4*r*E) = 16*((s.card:ℝ)*(r*(∑ i ∈ s, e i))) by
    linear_combination -4*(s.card:ℝ)*r*he]
  convert h1 using 1
  ring

theorem axes {u v x y a b : ℝ}
    (h1 : u ≤ a*x) (h2 : v ≤ b*y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u+v)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  apply (pow_le_pow_left₀ (add_nonneg hu hv) (add_le_add h1 h2) 2).trans
  nlinarith [sq_nonneg (a*y-b*x)]

theorem lower {r d t : ℝ} (ht : 0 < t)
    (hd : d^2 ≤ (4*r+2)*t^2) : ((d/t)^2-2)/4 ≤ r := by
  rw [div_pow]
  have h := (div_le_iff₀ (pow_pos ht 2)).mpr hd
  linarith

theorem attain {m : ℕ} (hm : 0 < m) :
    (m:ℝ)*(1/(m:ℝ))^2 = 1/(m:ℝ) := by
  field_simp

end BOC.RankMask
#print axioms BOC.RankMask.unique
#print axioms BOC.RankMask.trace
#print axioms BOC.RankMask.subsample
#print axioms BOC.RankMask.cut
#print axioms BOC.RankMask.axes
#print axioms BOC.RankMask.lower
#print axioms BOC.RankMask.attain
