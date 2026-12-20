import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepRigid

theorem empty (d r s h t e : ℝ)
    (hd : d ≤ r+s) (hs : s ≤ 15*h) (ht : t ≤ d)
    (ha : 4*r ≤ d+2*t+e) : d ≤ e+60*h := by linarith

theorem surplus (d q v t h e r s g f : ℝ)
    (hq : q=d-r-s) (hv : t-h-r-s ≤ v) (hs : s ≤ 15*h)
    (hu : 4*r+q+2*v+f+g ≤ d+2*t+e) :
    r+f+g ≤ e+47*h := by linarith

theorem integerLoss (l : ℕ) (h : 3 ≤ l) : 2*(l+1) ≤ 3*l := by omega

theorem pairLoss (a b c : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ua : a ≤ 2) (ub : b ≤ 2) (hc : c ≠ 0) :
    4*(a*b-c^2) ≤ 3*a*b := by
  have u : a*b ≤ 4 := by nlinarith [mul_nonneg (show 0 ≤ 2-a by omega) (show 0 ≤ b by omega)]
  rcases lt_or_gt_of_ne hc with hn | hp
  · nlinarith [show c ≤ -1 by omega]
  · nlinarith [show 1 ≤ c by omega]

theorem rows (r f g s h e b : ℝ) (hs : s ≤ 15*h)
    (hr : 0 ≤ r) (hg : 0 ≤ g) (hb : b ≤ 5*f)
    (hf : r+f+g ≤ e+47*h) :
    r+s+b+4*g ≤ 5*e+250*h := by linarith

theorem imageSize (h b t d : ℤ) (hd : d=h+b+t) :
    2*h+b=d+h-t := by omega

theorem blocks (d h t k R : ℤ)
    (hu : d+h-t ≤ d-k+2*R) (hl : d-k ≤ d+h-t+2*R) :
    -(2*R) ≤ k+h-t ∧ k+h-t ≤ 2*R := by omega

theorem diagonal (a b k h r w : ℤ)
    (h0 : 0 ≤ h) (hr : r ≤ w) (hk : k+h-a ≤ 2*r)
    (ha : a+b ≤ 2*k+w) : b-a ≤ 5*w := by omega

theorem sumError (r s t u z e : ℝ)
    (h : r+s+t+u ≤ 5*e+250*(8*z+z)) :
    5*(r+s+t+u) ≤ 25*e+11250*z := by linarith

#print axioms empty
#print axioms surplus
#print axioms integerLoss
#print axioms pairLoss
#print axioms rows
#print axioms imageSize
#print axioms blocks
#print axioms diagonal
#print axioms sumError

end BOC.HeightStepRigid
