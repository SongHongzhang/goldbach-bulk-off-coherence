import Mathlib

namespace BOC.HeightBand

open Finset

theorem atMostOne (m x y a b t : ℕ)
    (hm : m = a*b*t) (hx : x^3 ≥ m) (hy : y^2 < m)
    (ha : x < a) (hb : x < b) (ha' : a ≤ y) (hb' : b ≤ y)
    (ht : t = 1 ∨ x < t) : False := by
  rcases ht with rfl|h
  · rw [hm, mul_one, sq] at hy
    exact (not_lt_of_ge (Nat.mul_le_mul ha' hb')) hy
  rw [hm, pow_succ, sq] at hx
  exact (not_lt_of_ge hx) (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt ha hb) h)

theorem survive (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    (i+j)%3 = 0 ↔ i = 0 ∧ j = 0 := by omega

theorem mask (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    (if (i+j)%3 = 0 then 1 else (0:ℤ)) = (1-i:ℤ)*(1-j:ℤ) := by
  interval_cases i <;> interval_cases j <;> decide

theorem fair (u v : ℝ) : (1+u)/2 + (1-u)/2 = 1 ∧
    (1+v)/2 - (1-v)/2 = v := by constructor <;> ring

theorem excess (x y z a b : ℝ) (hx : a = x+z) (hy : b = y+z) :
    a-b=x-y := by rw [hx,hy];ring

theorem center (u v x y c : ℝ) :
    (u*x+u*(1-x)/2+v*(1-y)/2+max c 0+1/2) -
    (v*y+v*(1-y)/2+u*(1-x)/2+max (-c) 0+1/2) = u*x-v*y+c := by
  rcases le_total 0 c with h|h
  · rw [max_eq_left h, max_eq_right (by linarith : -c ≤ 0)]
    ring
  rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -c)]
  ring

theorem rankStep (d a r t : ℝ) (ht : 0 < t) (h : t*(2*r-1)=d+a)
    (hr : 1/2 ≤ r) : -a ≤ d := by
  have := mul_nonneg ht.le (by linarith : 0 ≤ 2*r-1)
  linarith

theorem gap (j e t u : ℝ) (ht : 0 < t) (h : t*u = j + 1/2304 + e)
    (he : |e| < 1/4608) (hj : j < -(1/1152)) : u < -1/(4608*t) := by
  rw [lt_div_iff₀ (by positivity : 0 < 4608*t)]
  nlinarith [(abs_lt.mp he).2]

def step (x : ℤ × ℤ) : ℤ × ℤ := (-4*x.2,x.1+x.2)

def readout (a : ℤ) (x : ℤ × ℤ) : ℤ := a*x.1+2*x.2

theorem twoDim (a : ℤ) :
    readout a (1,0) = a ∧ readout a (step (1,0)) = 2 ∧
    readout a (step (step (1,0))) = 2-4*a := by
  simp [readout, step]
  ring

theorem toggle (x y : ℝ) : ((x+y)/2+(y+x)/2)/2 = (x+y)/2 := by ring

#print axioms twoDim
#print axioms toggle
#print axioms atMostOne
#print axioms survive
#print axioms mask
#print axioms fair
#print axioms excess
#print axioms center
#print axioms rankStep
#print axioms gap
end BOC.HeightBand
