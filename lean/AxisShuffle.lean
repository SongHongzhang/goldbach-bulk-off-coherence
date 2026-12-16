import Mathlib

namespace BOC.AxisShuffle

theorem opposite {i j m : ℝ} :
    m - min i (m-j) - min (m-i) j = |i+j-m| := by
  rcases le_total (i+j) m with h|h
  · rw [min_eq_left (by linarith), min_eq_right (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (by linarith), min_eq_left (by linarith),
      abs_of_nonneg (by linarith)]
    ring

theorem product (x y u v : ℝ) :
    ((x+u)*(y-v) + (x-u)*(y+v))/2 = x*y-u*v := by ring

theorem pair (m s : ℝ) :
    m^2*s - m*s - m*s = (m-1)^2*s-s := by ring

theorem axis (x y s : ℝ) :
    x*y*s - y*s - x*s = (x-1)*(y-1)*s - s := by ring

theorem shift {x y n w : ℤ} (h : x+y=w) (g : w ≠ n) :
    n-x ≠ y ∧ n-y ≠ x := by omega

theorem balance {x y m e : ℝ} (hx : |2*x-m| ≤ e) (hy : |2*y-m| ≤ e) :
    |x+y-m| ≤ e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem signGap {s b r d : ℝ} (hs : 1/2 ≤ s-b) (hr : 0 ≤ r)
    (hd : d ≤ 1/8) : d + (0-s) - (r-b) ≤ -(3/8) := by linarith

theorem shared {α : Type*} [Fintype α] (e : Equiv.Perm α) (f : α → ℝ) :
    ∑ x, f (e x) = ∑ x, f x := Equiv.sum_comp e f

#print axioms opposite
#print axioms product
#print axioms pair
#print axioms axis
#print axioms shift
#print axioms balance
#print axioms signGap
#print axioms shared

end BOC.AxisShuffle
