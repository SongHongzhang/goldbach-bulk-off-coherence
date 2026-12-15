import Mathlib

namespace BOC.MidMarks
open Finset

theorem forbid {p : ℝ} (h : 1 < p) :
    (1-1/p)*(1-1/(p-1)) = 1-2/p := by
  have : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem mark {p : ℝ} (h : 1 < p) :
    (1-1/p)*(1/(p-1)) = 1/p := by
  have : p-1 ≠ 0 := by linarith
  field_simp

theorem nested {m r j : ℕ} (hr : r ≤ m) (hj : j ≤ r) :
    m.choose j ≤ m.choose r * r.choose j := by
  rw [Nat.choose_mul hj]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))

theorem four (a b c d i j : ℝ) :
    a*(1-i)*(1-j)+b*i*(1-j)+c*(1-i)*j+d*i*j =
    a+(b-a)*i+(c-a)*j+(d-b-c+a)*i*j := by ring

theorem split {ι : Type*} (s : Finset ι) (i j p q : ι → ℝ) :
    (∑ x ∈ s, (i x-p x)*(j x-q x)) =
      (∑ x ∈ s, i x*j x) - (∑ x ∈ s, p x*q x) -
      (∑ x ∈ s, (i x-p x)*q x) - ∑ x ∈ s, p x*(j x-q x) := by
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem contrast (a b c d t u v z e : ℝ) :
    a*(t+e)+b*(u-e)+c*(v-e)+d*(z+e) - (a*t+b*u+c*v+d*z) =
    e*(d-b-c+a) := by ring

theorem empty {a : ℝ} (ha : 0 ≤ a) (h : a ≤ 1/2) :
    0 ≤ (1-a)^2-a^2 ∧ a*(1-a)+a^2 = a ∧ 0 ≤ a*(1-a)+a^2 := by
  constructor
  · nlinarith
  · exact ⟨by ring, by nlinarith⟩

theorem calibrate {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (y⁻¹)^2 * (x^2 * (y/x)^2) = 1 := by field_simp

end BOC.MidMarks
#print axioms BOC.MidMarks.forbid
#print axioms BOC.MidMarks.mark
#print axioms BOC.MidMarks.nested
#print axioms BOC.MidMarks.four
#print axioms BOC.MidMarks.split
#print axioms BOC.MidMarks.contrast
#print axioms BOC.MidMarks.empty
#print axioms BOC.MidMarks.calibrate
