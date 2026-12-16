import Mathlib
namespace BOC.HeightCotinga

theorem gather (d t p x v : ℕ) :
    x + t * (d * p) = v ↔ x + (d * t) * p = v := by
  rw [← mul_assoc, mul_comm t]

theorem charge (a b : ℕ) (h : b ∣ a) :
    (b : ℝ) * (↑(a / b) : ℝ) = a := by
  exact_mod_cast Nat.mul_div_cancel' h

theorem ternary (k m : ℕ) :
    2*(k+m+1)*(k+m+2) ≤ (k+1)*(k+2)*(m+1)*(m+2) := by
  have a : k+m+1 ≤ (k+1)*(m+1) := by nlinarith
  have b : 2*(k+m+2) ≤ (k+2)*(m+2) := by nlinarith
  calc
    _ = (k+m+1)*(2*(k+m+2)) := by ring
    _ ≤ _ := (Nat.mul_le_mul a b).trans_eq (by ring)

theorem localZero (p : ℝ) (hp : 1 < p) :
    (1 + 1/(p-1)) * (1-1/p) = 1 := by
  have u : 0 < p-1 := by linarith
  have v : 0 < p := by linarith
  field_simp
  ring

theorem localFree (p : ℝ) (hp : 2 < p) :
    (1 - 1/(p-1)^2) * (1+1/(p*(p-2))) = 1 := by
  have u : 0 < p-1 := by linarith
  have v : 0 < p-2 := by linarith
  have w : 0 < p := by linarith
  field_simp
  ring

theorem localFixed (p : ℝ) (hp : 2 < p) :
    (1 - 1/(p-1)^2) * ((p-1)/(p-2)) = p/(p-1) := by
  have u : 0 < p-1 := by linarith
  have v : 0 < p-2 := by linarith
  field_simp
  ring

theorem localAP (p c : ℝ) (hp : 1 < p) (e : c = p-1 ∨ c = -1) :
    1-c/(p-1) = if c = -1 then p/(p-1) else 0 := by
  have : 0 < p-1 := by linarith
  rcases e with h|h
  · rw [ite_eq_right (by linarith : c ≠ -1), h, div_self this.ne', sub_self]
  · rw [h, ite_eq_left rfl]
    field_simp
    ring

theorem shared (p d t : ℕ) (hp : Nat.Prime p) (h : p ∣ t) :
    (p ∣ d*t) ∧ ¬(p ∣ d ∧ ¬p ∣ t) := by
  exact ⟨hp.dvd_mul.mpr (Or.inr h), fun e => e.2 h⟩

#print axioms gather
#print axioms charge
#print axioms ternary
#print axioms localZero
#print axioms localFree
#print axioms localFixed
#print axioms localAP
#print axioms shared
end BOC.HeightCotinga
