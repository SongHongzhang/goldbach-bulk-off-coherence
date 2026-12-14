import Mathlib

namespace BOC.LegendreLoss

theorem step (t : ℝ) (l : ℝ) (hl : 0 < l) :
    t^2 / (l^2 + t^2) - t^2 / ((l+1)^2 + t^2) =
    (2*l+1) * t^2 / ((l^2 + t^2) * ((l+1)^2 + t^2)) := by
  have ha : 0 < l^2 + t^2 := by positivity
  have hb : 0 < (l+1)^2 + t^2 := by positivity
  field_simp
  ring

theorem tail (t : ℝ) (n : ℕ) :
    1 / (1 + t^2) + (∑ j ∈ Finset.range n,
      (2*((j:ℝ)+1)+1) * t^2 /
       ((((j:ℝ)+1)^2 + t^2) * (((j:ℝ)+1+1)^2 + t^2))) =
    1 - t^2 / (((n:ℝ)+1)^2 + t^2) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, zero_add, one_pow]
    have h : 0 < 1 + t^2 := by positivity
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, ← step t ((n:ℝ)+1) (by positivity),
      Nat.cast_succ]
    ring

theorem generalStep (b t l r : ℝ) (hb : 1/2 < b) (hl : 0 ≤ l) :
    r / (2*b-1) - (r * ((b-1-l)^2+t^2) / ((b+l)^2+t^2)) / (2*b-1)
      = (2*l+1) * r / ((b+l)^2+t^2) := by
  have ha : 0 < b+l := by linarith
  have hd : 0 < (b+l)^2+t^2 := by positivity
  have he : 0 < 2*b-1 := by linarith
  field_simp
  ring

theorem reflect (E P N p q : ℝ) (h : E = P + N) (hp : p ≤ P) (hq : q ≤ N) :
    2*p - E ≤ P - N ∧ P - N ≤ E - 2*q := by
  constructor <;> linarith

end BOC.LegendreLoss
#print axioms BOC.LegendreLoss.step
#print axioms BOC.LegendreLoss.tail
#print axioms BOC.LegendreLoss.reflect
#print axioms BOC.LegendreLoss.generalStep
