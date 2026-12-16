import Mathlib

namespace BOC.HeightAuklet

theorem factor (p b : ℝ) (hp : 1 < p) :
    (1-1/p)*(1+(p*b-1)/(p-1)^2) = 1-(1-b)/(p-1) := by
  have h : p ≠ 0 := by linarith
  have h1 : p-1 ≠ 0 := by linarith
  field_simp
  ring

theorem shortRoom (h c b z : ℝ) (hz : 0 ≤ z) (hc : b ≤ c*h) :
    h/2-(c+2)*h*z+b*z ≤ h/2-2*h*z := by
  nlinarith [mul_le_mul_of_nonneg_right hc hz]

theorem weight (l d a b : ℝ) :
    l-(d+a+b) = (l-d)-a-b := by ring

theorem tailMain (t l f v s : ℝ) :
    v*s*(t*(l-f))-v*s=v*s*(t*(l-f)-1) := by ring

theorem switchSide (m r b e : ℝ) (h : r + b = m + e) (c : ℝ) :
    r - c = (m - c) - b + e := by linarith

theorem signed (m r b e : ℝ) (h : r+b=m+e) (y : ℝ) :
    y+r = y+m-b+e := by linarith

theorem rescale (h c n a : ℝ) (hc : c ≠ 0) (hn : n ≠ 0) :
    h/(c*n)*(h*a) = h^2/(c*n)*a := by field_simp

theorem changeLog (h l a : ℝ) (ha : 0 ≤ a) :
    |(l-h)*a|=|l-h| * a := by rw [abs_mul,abs_of_nonneg ha]

theorem sufficient (t u e j : ℝ) (hj : j=t-u+e)
    (hu : u ≤ t+1/2304) (he : -(1/2304) ≤ e) :
    -(1/1152) ≤ j := by linarith

theorem largePair (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (x y t : ℝ) (hx : u ≤ x) (hy : v ≤ y) (ht : 0 ≤ t) :
    t*(u*v) ≤ t*(x*y) := by
  exact mul_le_mul_of_nonneg_left (mul_le_mul hx hy hv.le (hu.trans_le hx).le) ht

#print axioms factor
#print axioms shortRoom
#print axioms weight
#print axioms tailMain
#print axioms switchSide
#print axioms signed
#print axioms rescale
#print axioms changeLog
#print axioms sufficient
#print axioms largePair
end BOC.HeightAuklet
