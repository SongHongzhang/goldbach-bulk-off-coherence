import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepSwitch

theorem mate (x y n s : ℤ) (h : x+y=n) : n+s-y=x+s := by omega

theorem isolate (x s z p : ℤ) (hx : 2*z < x) (hs : -z ≤ s)
    (hp : 1 < p ∧ p ≤ z) (hd : p ∣ x+s) :
    ¬ (x+s ≤ z ∨ ∀ d : ℤ, 1 < d → d ≤ z → ¬ d ∣ x+s) := by
  rintro (h | h)
  · omega
  · exact h p hp.1 hp.2 hd

theorem plus (p q a b : ℝ) :
    a*q-p*b=(a-p)*q+p*(q-b) := by ring

theorem minus (p q a b : ℝ) :
    a*b-p*q=(a-p)*b+p*(b-q) := by ring

theorem gain (p q a b : ℝ) (hq : q=0 ∨ q=1) (h : q*b=0) :
    (a*q-p*b)*q=a*q ∧ (a*b-p*q)*q= -p*q := by
  rcases hq with rfl | rfl
  · simp
  · simp at h
    simp [h]

theorem rounding (p q a b : ℝ) (hp : p=0 ∨ p=1) (hq : q=0 ∨ q=1)
    (ha : 0 ≤ a ∧ a ≤ 2) (hb : 0 ≤ b ∧ b ≤ 2) (h : p*a=0) :
    (0 ≤ p+(a*q-p*b)/8 ∧ p+(a*q-p*b)/8 ≤ 1) ∧
    (0 ≤ p+(a*b-p*q)/8 ∧ p+(a*b-p*q)/8 ≤ 1) := by
  have h1 := mul_nonneg ha.1 hb.1
  have h2 : a*b ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) hb.1]
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    constructor <;> constructor <;> nlinarith

theorem diff (p q a b : ℤ) :
    a*b-p*q=(a-p)*b+p*(b-q) := by ring

theorem center (p q u : ℤ) :
    u*q+q*u-(p*q+q*p)=2*((u-p)*q) := by ring

theorem mass (p e r : ℝ) (hr : |r| ≤ e) :
    p/4-e ≤ p/4+r ∧ -p/4+r ≤ -p/4+e := by
  rw [abs_le] at hr
  constructor <;> linarith

theorem sameRank (p q r t a b : ℝ) :
    (a*(p-t*r)+b)-(a*(q-t*r)+b)=a*(p-q) := by ring

#print axioms mate
#print axioms isolate
#print axioms plus
#print axioms minus
#print axioms gain
#print axioms rounding
#print axioms diff
#print axioms center
#print axioms mass
#print axioms sameRank

end BOC.HeightStepSwitch
