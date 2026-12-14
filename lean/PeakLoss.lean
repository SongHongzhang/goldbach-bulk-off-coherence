import Mathlib

noncomputable section
namespace BOC.PeakLoss

open Finset

theorem weighted {ι : Type*} (s : Finset ι) (w k : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * k i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (k i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * k i)
  have h1 : (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * k i)) =
      ∑ i ∈ s, w i * k i := by
    apply sum_congr rfl
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have h2 : (∑ i ∈ s, (Real.sqrt (w i))^2) = ∑ i ∈ s, w i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have h3 : (∑ i ∈ s, (Real.sqrt (w i) * k i)^2) = ∑ i ∈ s, w i * (k i)^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rwa [h1, h2, h3] at h

theorem loss {a b c t s L : ℝ} (hc : 0 ≤ c)
    (ht : 0 < t) (hs : 0 < s) (hl : 0 ≤ L) (h1 : c*t*s ≤ a)
    (h2 : a^2 ≤ L*b) (h3 : b ≤ t*s*(1+s)) :
    c^2*t*s ≤ L*(1+s) := by
  apply le_of_mul_le_mul_right _ (mul_pos ht hs)
  calc
    _ = (c*t*s)^2 := by ring
    _ ≤ a^2 := pow_le_pow_left₀ (by positivity) h1 2
    _ ≤ L*b := h2
    _ ≤ L*(t*s*(1+s)) := mul_le_mul_of_nonneg_left h3 hl
    _ = _ := by ring

theorem localFactor (a z : ℝ) :
    1-a^2*z - (1+a*z)*(1-(a+a^2)*z+a^2*z^2) = a^3*z^2*(1-z) := by ring

theorem coefficient (p : ℝ) (hp : 1 < p) :
    1/(p-1) + (1/(p-1))^2 - (1/p+2/p^2) = (3*p-2)/(p^2*(p-1)^2) := by
  have h : 0 < p := by linarith
  have k : 0 < p-1 := by linarith
  field_simp
  ring

theorem shape {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 ≤ 3-2*t-(2-t)*Real.log (2-t) := by
  have h : 0 < 2-t := by linarith
  have h1 := Real.log_le_sub_one_of_pos h
  nlinarith [mul_le_mul_of_nonneg_left h1 h.le]

theorem smallLoss {h H p ε : ℝ} (hh : 0 ≤ h) (hH : 0 < H)
    (hp : 0 < p) (hl : Real.log p ≤ h) (hu : p ≤ (1-ε)*H) :
    ε*h/p ≤ h/p - Real.log p/H := by
  rw [le_sub_comm, ← sub_div, div_le_div_iff₀ hH hp]
  nlinarith [mul_le_mul_of_nonneg_right hl hp.le, mul_le_mul_of_nonneg_left hu hh]

end BOC.PeakLoss
#print axioms BOC.PeakLoss.weighted
#print axioms BOC.PeakLoss.loss
#print axioms BOC.PeakLoss.localFactor
#print axioms BOC.PeakLoss.coefficient
#print axioms BOC.PeakLoss.shape
#print axioms BOC.PeakLoss.smallLoss
