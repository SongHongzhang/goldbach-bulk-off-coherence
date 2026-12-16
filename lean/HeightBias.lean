import Mathlib

namespace BOC.HeightBias

def plus : List (List ℕ) :=
  [[67,257],[23,23,31],[14759],[13,883],[4919],[59,139],[11,31,101],[17,5113]]

def minus : List (List ℕ) :=
  [[18859],[11,1789],[21319],[17,1447],[31159],[44279],[97,727],[47,2617]]

def blocks (e : ℤ) : List ℕ :=
  (List.range 8).map (fun j => (6561+820*(-30+e*2^j)).natAbs)

theorem plusTable : plus.map List.prod = blocks 1 := by decide +kernel
theorem minusTable : minus.map List.prod = blocks (-1) := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem primes : ∀ p ∈ (plus++minus).flatten, Nat.Prime p := by
  simp [plus, minus]
  norm_num

def localTerm (p : ℕ) (l : List (List ℕ)) : ℚ :=
  1 - (l.map fun row => (1 - 1 / (p:ℚ) ^ (row.count p))).sum / 1640

def value (l : List (List ℕ)) : ℚ :=
  (l.flatten.eraseDups.map fun p => localTerm p l).prod

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reverse : 1001*value plus < 1000*value minus := by decide +kernel

theorem detRatio : 3*(blocks 1).prod < (blocks (-1)).prod := by decide +kernel

theorem power (b : ℕ) :
    (3:ZMod 32)^(8*b)=1 := by
  rw [pow_mul, show (3:ZMod 32)^8=1 by decide,one_pow]

theorem isolate (a b s d : ℤ) (h : a=32*s+1) :
    a + 4*s*(d+b) = 1+4*s*(8+d+b) := by rw [h]; ring

theorem opposite (x : ℤ) (h : x^2=1) (h1 : x ≠ 1) : x = -1 := by
  have g : (x-1)*(x+1)=0 := by nlinarith
  rcases mul_eq_zero.mp g with g|g <;> omega

theorem logBound (x : ℝ) (hu : x ≤ 1/2) :
    x ≤ -Real.log (1-x) ∧ -Real.log (1-x) ≤ x+2*x^2 := by
  constructor
  · linarith [Real.log_le_sub_one_of_pos (show 0 < 1-x by linarith)]
  · have hp : 0 < 1-x := by linarith
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h
    apply h.trans
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg x)]

theorem price (x y z c : ℝ) (h : 20+c ≤ x) (g : y ≤ 12+c) (k : z ≤ 1) :
    1 ≤ x-y-z := by linarith

#print axioms plusTable
#print axioms minusTable
#print axioms primes
#print axioms reverse
#print axioms detRatio
#print axioms power
#print axioms isolate
#print axioms opposite
#print axioms logBound
#print axioms price

end BOC.HeightBias
