import Mathlib

namespace BOC.HeightCrane
open Finset

theorem lowGap (t a b : ℝ) (h : 0 < t)
    (ha : a ≤ 2*t) (hb : t ≤ b) : a ≠ 4*b := by linarith

theorem highGap (t a b : ℝ) (h : 0 < t)
    (ha : a ≤ 4*t) (hb : 2*t ≤ b) : a ≠ 4*b := by linarith

theorem hadamard (x y : ℝ) :
    (x+y)^2+(x-y)^2 = 2*(x^2+y^2) := by ring

theorem fixedLine (u v : ℝ) (a b : ℕ) (ha : a = 2) (hb : b = 1) :
    u*a*v = 2*(u*b*v) := by rw [ha,hb]; norm_num; ring

theorem cut (a b e f c d : ℕ) (ha : a ≤ 78*e) (hb : b ≤ 78*f)
    (hc : c ≤ 2*(a+b)) (hd : d ≤ 2*(a+b)) :
    c+d ≤ 312*(e+f) := by omega

theorem missed (k n t : ℕ) (h : n ≤ k+t) (mn : k ≤ n+t) :
    k-t ≤ n ∧ n-t ≤ k := by omega

theorem fraction (a b i : ℝ) (hi : 0 ≤ i) (ha : a ≤ b)
    (hb : i < b) : (a-i)/(b-i) ≤ a/b := by
  rw [div_le_div_iff₀ (by linarith : 0 < b-i) (by linarith : 0 < b)]
  nlinarith

theorem slack (m n q c z : ℝ) (h : q ≤ c+z) (k : c ≤ n+2*m+z) :
    q-n-2*m ≤ 2*z := by linarith

theorem threshold (x y z : ℝ) (h : |x-y| ≤ z) (n : ℝ) :
    |max (n+2*x) (4*x) - max (n+2*y) (4*y)| ≤ 4*z := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [abs_le]
  rcases le_total (n+2*x) (4*x) with hx|hx <;>
    rcases le_total (n+2*y) (4*y) with hy|hy <;>
    simp only [max_eq_right, max_eq_left, hx, hy] <;> constructor <;> linarith

#print axioms lowGap
#print axioms highGap
#print axioms hadamard
#print axioms fixedLine
#print axioms cut
#print axioms missed
#print axioms fraction
#print axioms slack
#print axioms threshold

end BOC.HeightCrane
