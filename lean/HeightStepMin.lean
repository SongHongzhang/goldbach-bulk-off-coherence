import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepMin

theorem minor (q v d r c a b : ℤ) (h : d = q+r+c)
    (f : v+2*(r+c) ≥ d+b-a) : v-q ≥ b-a-r-c := by omega

theorem low (E d r c a b v q : ℤ)
    (h : d = q+r+c) (f : v+2*(r+c) ≥ d+b-a)
    (hq : E ≥ 12*r+4*(q+2*(v-q))) (hc : c ≤ 11*a) :
    4*d+8*b-140*a ≤ E := by omega

theorem empty (E d r c a b : ℤ)
    (h : d ≤ r+c) (he : 12*r ≤ E) (ha : 0 ≤ a)
    (hc : c ≤ 11*a) (hb : b ≤ d) :
    4*d+8*b-140*a ≤ E := by omega

theorem light (x : ℤ) (h : x%2=1) : 1 ≤ x^2 := by
  rcases le_or_gt x (-1) with ha|ha
  · nlinarith
  · have : 1 ≤ x := by omega
    nlinarith

theorem pair (x y : ℤ) :
    (2*x+2*y)^2+(2*x-2*y)^2=8*(x^2+y^2) := by ring

theorem upper (a b c : ℤ) :
    a+4*(b-c)+16*c=4*(a+b+c)+8*c-3*a := by ring

theorem support (x y u v : ℤ) (h : u ≤ x) (k : v ≤ y)
    (hy : 0 ≤ v) : v ≤ x-u+3*y-v ∧ 2*x+u ≤ 3*x := by omega

theorem recover (E d b a : ℝ) (h : 4*d+8*b-140*a ≤ E)
    (k : E ≤ 4*d+8*b-3*a) :
    (E-4*d)/8 + 3*a/8 ≤ b ∧ b ≤ (E-4*d)/8 + 35*a/2 := by
  constructor <;> linarith

theorem compare (E d b a r m : ℝ)
    (h : 4*d+8*b-140*a ≤ E) (k : E ≤ 4*d+8*b-3*a) :
    m*r-(E-4*d)/8-35*a/2 ≤ m*r-b ∧
    m*r-b ≤ m*r-(E-4*d)/8-3*a/8 := by constructor <;> linarith

#print axioms minor
#print axioms low
#print axioms empty
#print axioms light
#print axioms pair
#print axioms upper
#print axioms support
#print axioms recover
#print axioms compare

end BOC.HeightStepMin
