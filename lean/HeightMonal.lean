import Mathlib

namespace BOC.HeightMonal

theorem positive (a b : ℝ) :
    1*(1/a)*1+1/b = (1/a+1/b)*(1:ℝ) ∧ 1*(1/a)*1-1/a = 0 := by
  constructor <;> ring

theorem negative (a b : ℝ) :
    (-1)*(1/b)*(-1)+(-1)/b = 0 ∧
    (-1)*(1/b)*(-1)-(-1)/a = 1/a+1/b := by
  constructor <;> ring

theorem signSplit (a b p q : ℝ) :
    p/a+q/b+(p-q)/b = (1/a+1/b)*p ∧
    p/a+q/b-(p-q)/a = (1/a+1/b)*q := by
  constructor <;> ring

theorem count (m r e : ℝ) (h : 2*m-25*e ≤ 2*r) : m-r ≤ 25*e/2 := by linarith

theorem nearHalf (a t : ℝ) (ha : 0 ≤ a) (ht : t^2 = a*(a+1))
    (hp : a ≤ t) :
    (2*a+1-2*t)*(2*a+1+2*t) = 1 ∧ t ≤ a+1/2 := by
  constructor
  · nlinarith
  · nlinarith

theorem squareBound (p x y k : ℝ) (hx : 0 ≤ x) (hy : y ≤ k)
    (h : p ≤ x*(x+y)) : p-k*x ≤ x^2 := by nlinarith

theorem translate (e f q s : ℝ) (hs : 0 < s)
    (h : 0 ≤ (1-s)*e+s*f-s*(1-s)*q) :
    (1-s)*q-(1-s)*e/s ≤ f := by
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs]
  nlinarith

theorem readLoss (p q j s c : ℝ) (hj : j = s-c+p-q)
    (hq : s ≤ q) : j-max p q ≤ -c := by
  linarith [le_max_left p q]

#print axioms positive
#print axioms negative
#print axioms signSplit
#print axioms count
#print axioms nearHalf
#print axioms squareBound
#print axioms translate
#print axioms readLoss

end BOC.HeightMonal
