import Mathlib

namespace BOC.HeightCoquette

def m : ℕ := 1885107369798300628981297352055
def a : ℕ := 3316923598096294713661

def hits (j : ℕ) : Bool :=
  decide (1 < Nat.gcd (a + 2^j) m) &&
  decide (1 < Nat.gcd (a + (m-1)*2^j) m)

theorem unitPeriod : Nat.gcd a m = 1 ∧ 2^720 % m = 1 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem table : (List.range 720).all hits = true := by decide +kernel

theorem periodic (j : ℕ) : (2:ℕ)^j % m = 2^(j%720) % m := by
  have h : (2:ℕ)^720 ≡ 1 [MOD m] := by
    change 2^720 % m = 1 % m
    rw [unitPeriod.2]
    decide
  have e := (h.pow (j/720)).mul_left (2^(j%720))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at e
  exact e

theorem covering (j : ℕ) : 1 < Nat.gcd (a + 2^j) m ∧ 1 < Nat.gcd (a + (m-1)*2^j) m := by
  have h := List.all_eq_true.mp table (j%720) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [hits, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : 2^j ≡ 2^(j%720) [MOD m] := periodic j
  have ha := e.add_left a
  have hb := (e.mul_left (m-1)).add_left a
  rw [ha.gcd_eq, hb.gcd_eq]
  exact h

theorem coeff (h z v x : ℝ) :
    v*(h+x)*(h-z)=v*h^2+v*h*(x-z)-v*x*z := by ring

theorem diff (s t b u v : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : s ≤ b+u) (hy : t ≤ b+v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |s-t| ≤ b+u+v := by grind

#print axioms unitPeriod
#print axioms table
#print axioms periodic
#print axioms covering
#print axioms coeff
#print axioms diff

end BOC.HeightCoquette
