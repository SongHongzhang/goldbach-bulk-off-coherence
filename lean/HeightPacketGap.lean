import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPacketGap

theorem middleCancel (a b : ℤ) : a + (-a) = 0 ∧ -b + b = 0 := by
  omega

theorem middleRest (a c : ℤ) : (a-c)-(a+(-c)) = 0 := by ring

theorem secondOutput (g u r : ℤ) :
    let f := -u*g
    let j := r-u*f
    f+u*g = 0 ∧ j+u*f = r := by
  dsimp
  constructor <;> ring

theorem oddSigns (a b c : ℤ) (ha : a=1 ∨ a= -1)
    (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) :
    1 ≤ a+b+c ∨ a+b+c ≤ -1 := by omega

theorem unitWitness (q m : ℤ) (h : q=6*m+1) (a : ℤ)
    (ha : a ∣ q) (hb : a ∣ m) : a ∣ 1 := by
  have hh := dvd_sub ha (dvd_mul_of_dvd_right hb 6)
  rwa [show q-6*m=1 by omega] at hh

theorem translated (k : ℤ) :
    6*k+3-8 = 6*(k-1)+1 ∧ 6*k+3+4 = 6*(k+1)+1 := by omega

theorem windowRatio (M q : ℝ) (hM : 0 < M) (hq : 0 < q) :
    (M-q)/M = ((M-q)/q)/(M/q) := by
  field_simp

#print axioms middleCancel
#print axioms middleRest
#print axioms secondOutput
#print axioms oddSigns
#print axioms unitWitness
#print axioms translated
#print axioms windowRatio

end BOC.HeightPacketGap
