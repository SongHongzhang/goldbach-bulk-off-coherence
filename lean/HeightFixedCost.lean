import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightFixedCost

theorem chooseMarker (t : ℤ) :
    (t-3)%2=1 ∨ (t-3)%4=2 ∨ (t-5)%4=2 := by omega

theorem opposite (d h : ℤ) (k : ℤ) (hd : d=(2*k+1)*h) :
    (d-h=4*(k/2)*h ∧ d+h=(4*(k/2)+2)*h) ∨
    (d-h=(4*(k/2)+2)*h ∧ d+h=4*(k/2+1)*h) := by
  have hk : k=2*(k/2) ∨ k=2*(k/2)+1 := by omega
  rcases hk with hk|hk
  · left
    rw [hd, hk]
    have e : (2*(k/2))/2=k/2 := by omega
    rw [e]
    constructor <;> ring
  · right
    rw [hd, hk]
    have e : (2*(k/2)+1)/2=k/2 := by omega
    rw [e]
    constructor <;> ring

theorem detect (a : ℤ) :
    (a%3=35%3 → (2*a*4)%3 ≠ 0) ∧
    (a%3=35%3 → (2*a*8)%3 ≠ 0) ∧
    (a%5=21%5 → (2*a*8)%5 ≠ 0) := by omega

theorem doubleFixed (u v : ℤ) (h : v = -u) : u-v=2*u := by omega

theorem parityPair (x y : ℤ) :
    (x+y)%2 = (x-y)%2 := by omega

theorem signColumn (x : ℤ) (h : x^2 < 2) : x=0 ∨ x=1 ∨ x= -1 := by
  by_contra! he
  rcases le_or_gt 2 x with h1|h1
  · nlinarith
  · have hx : x ≤ -2 := by omega
    nlinarith

theorem rejectPair (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    2 ≤ x^2+y^2 := by
  have h1 : 0 < x^2 := sq_pos_of_ne_zero hx
  have h2 : 0 < y^2 := sq_pos_of_ne_zero hy
  omega

theorem countColumns (r l m : ℕ) (h : m ≤ l*r) (hr : r ≤ l) :
    m ≤ l^2 := by nlinarith

theorem writePair (x a b : ℤ) :
    (x*a+(-x)*(-b),x*b+(-x)*(-a)) = (x*(a+b),x*(a+b)) := by
  congr 1 <;> ring

#print axioms chooseMarker
#print axioms opposite
#print axioms detect
#print axioms doubleFixed
#print axioms parityPair
#print axioms signColumn
#print axioms rejectPair
#print axioms countColumns
#print axioms writePair

end BOC.HeightFixedCost
