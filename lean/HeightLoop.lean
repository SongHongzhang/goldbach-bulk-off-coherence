import Mathlib

namespace BOC.HeightLoop

open Finset
variable {ι : Type*} [Fintype ι]

def loop (b x y z w : ℤ) : ℤ :=
  (3*b+3*x)*(3*b+3*y)*(3*b+3*z)*(3*b-w)

theorem odd (b x y z w : ℤ) :
    loop b x y z w - loop b (-x) (-y) (-z) (-w) =
    2*(3*b)^3*(3*x+3*y+3*z-w) +
    54*b*(3*x*y*z-x*y*w-x*z*w-y*z*w) := by
  unfold loop
  ring

theorem rotate (f : ι → ι → ι → ι → ℤ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d =
    ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]

theorem cancel (f : ι → ℤ) (p : ι ≃ ι) :
    ∑ i, (3*f i-f (p i)-f (p (p i))-f (p (p (p i)))) = 0 := by
  simp only [sum_sub_distrib, ← mul_sum]
  have e (g : ι → ℤ) : ∑ i, g (p i) = ∑ i, g i := Equiv.sum_comp p g
  rw [e f, e (fun i => f (p i)), e f, e (fun i => f (p (p i))),
      e (fun i => f (p i)), e f]
  ring

theorem adjacent (b x y : ℤ) :
    (3*b+3*x)*(3*b-y) - (3*b-3*x)*(3*b+y) =
    6*b*(3*x-y) := by ring

theorem mix (b L u : ℤ) :
    16*(3*b)^3*L^2*u - 12*b*L^2*u =
    12*b*(36*b^2-1)*L^2*u := by ring

theorem positive (b : ℤ) (x : ℤ) (hx : |x| < b) :
    0 < 3*b+3*x ∧ 0 < 3*b-x ∧ 3*b+3*x ≤ 6*b ∧ 3*b-x ≤ 6*b := by
  rw [abs_lt] at hx
  omega

theorem coeff (b : ℤ) (hb : 1 ≤ b) :
    420*b^3 ≤ 12*b*(36*b^2-1) := by
  nlinarith [mul_nonneg (show 0 ≤ b by omega) (show 0 ≤ b^2-1 by nlinarith)]

theorem direction (b L u : ℤ) (hb : 1 ≤ b) (hl : 0 < L) :
    0 ≤ 12*b*(36*b^2-1)*L^2*u ↔ 0 ≤ u := by
  have hp : 0 < 36*b^2-1 := by nlinarith
  rw [mul_nonneg_iff_of_pos_left (by positivity)]

theorem ratio (b c r x : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hx : x ≤ c*b*r) (hy : 0 < x) :
    1/(c*b) ≤ r/x := by
  rw [div_le_div_iff₀ (by positivity) hy]
  linarith

theorem gap (x y u v t : ℝ) (hx : |u-x| ≤ t) (hy : |v-y| ≤ t)
    (h : y+2*t < x) : v < u := by
  rw [abs_le] at hx hy
  linarith

#print axioms odd
#print axioms rotate
#print axioms cancel
#print axioms adjacent
#print axioms mix
#print axioms positive
#print axioms coeff
#print axioms direction
#print axioms ratio
#print axioms gap

end BOC.HeightLoop
