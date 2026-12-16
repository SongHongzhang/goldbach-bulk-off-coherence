import Mathlib

namespace BOC.HeightFive

abbrev Pos := Fin 5
abbrev Op := Pos → Pos

def A : Op := ![1,2,3,4,0]
def Ai : Op := ![4,0,1,2,3]
def B : Op := ![1,4,0,2,3]
def C : Op := ![3,2,0,4,1]
def D : Op := ![3,2,4,1,0]
def F : Op := ![1,3,0,4,2]
def Z : Op := ![3,0,4,2,1]

def gate (u : Op) (b : Bool) : Op := if b then u else id
def maj (a b c : Bool) := (a && b) || (b && c) || (a && c)
def word (a b c : Bool) : Op :=
  gate B b ∘ gate A a ∘ gate C c ∘ gate D b ∘ gate Ai a ∘
    gate A c ∘ gate B b ∘ gate F c

theorem inverse : ∀ x, A (Ai x) = x ∧ Ai (A x) = x := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem truth : ∀ a b c x, word a b c x = gate Z (maj a b c) x := by decide

theorem project (a b c : Bool) : word a b c 0 = 3 ↔ maj a b c = true := by
  rw [truth]
  cases maj a b c <;> decide

theorem both : ∀ a b, maj a b false = (a && b) := by decide

theorem phase (a b t : ℤ) (ht : t = 0 ∨ t = 1) :
    b + (a-b)*t = if t = 1 then a else b := by
  rcases ht with rfl|rfl <;> simp

theorem polynomial (p : ℝ) :
    2*(p^3+3*p^2*(1-p))-1 = (3*(2*p-1)-(2*p-1)^3)/2 := by ring

theorem rise (x : ℝ) (h : 0 ≤ x) (hx : x ≤ 1/2) :
    11/8*x ≤ (3*x-x^3)/2 := by
  nlinarith [mul_nonneg h (mul_nonneg (sub_nonneg.mpr hx)
    (by linarith : 0 ≤ 1/2+x))]

theorem keep (x : ℝ) (h : 0 ≤ x) (hx : x ≤ 1) :
    x ≤ (3*x-x^3)/2 ∧ (3*x-x^3)/2 ≤ 1 := by
  constructor
  · nlinarith [mul_nonneg h (mul_nonneg (sub_nonneg.mpr hx)
      (by linarith : 0 ≤ 1+x))]
  nlinarith [mul_nonneg (sq_nonneg (1-x)) (by linarith : 0 ≤ x+2)]

theorem reject (p : ℝ) (h : 2*p-1 ≤ -1/2) : p < 1/3 := by linarith

#print axioms inverse
#print axioms truth
#print axioms project
#print axioms both
#print axioms phase
#print axioms polynomial
#print axioms rise
#print axioms keep
#print axioms reject
end BOC.HeightFive
