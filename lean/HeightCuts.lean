import Mathlib

namespace BOC.HeightCuts

def bits (x : ℕ) : ℕ :=
  x%2 + x/2%2 + x/4%2 + x/8%2 + x/16%2 + x/32%2

def cut (x : ℕ) : Bool :=
  [7,25,42,52,30,45,51].contains x

def wt (x : ℕ) : ℕ :=
  let f := fun c : ℕ => 4 ^ bits (x &&& c)
  24*(f 7 + f 25 + f 42 + f 52) + 11*(f 30 + f 45 + f 51)

set_option maxHeartbeats 4000000 in
theorem table : ∀ x : Fin 64,
    (if cut x.val then wt x.val = 294*2^(bits x.val)
    else wt x.val ≤ 252*2^(bits x.val)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem extend : ∀ x : Fin 64, ∀ e : Fin 6,
    cut x.val = true → x.val &&& 2^e.val = 0 →
    cut (x.val + 2^e.val) = false := by
  decide +kernel

theorem labels : 4*24 + 3*11 = (129 : ℕ) := by decide

theorem counts : (64-7) + 4*3 + 3*2 = (75 : ℕ) := by decide

theorem split (a b : ℕ) (h : a ≤ b) :
    (2:ℕ)^a * 2^(b-a) = 2^b := by rw [← pow_add, Nat.add_sub_of_le h]

theorem charge (w x y : ℝ) (hw : 0 ≤ w) (h : 1 ≤ y*x) :
    w ≤ y*(w*x) := by nlinarith [mul_le_mul_of_nonneg_left h hw]

theorem factor (a b t : ℝ) :
    a*t+b*t=(a+b)*t := by ring

theorem budget (x : ℝ) (hx : 0 ≤ x) (h : 75*x ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    75*x^m ≤ 1 := by
  have ht := pow_le_pow_of_le_one hx (show x ≤ 1 by linarith) hm
  rw [pow_one] at ht
  linarith

theorem batches (a b d : ℝ) (ha : a ≤ 7*d) (hb : b ≤ d) :
    a+b ≤ 8*d := by linarith

theorem mismatch (k : ℕ) (hk : 0 < k) :
    (129:ℕ)^k < 294^k := by
  exact Nat.pow_lt_pow_left (by decide) hk.ne'


#print axioms table
#print axioms extend
#print axioms labels
#print axioms counts
#print axioms split
#print axioms charge
#print axioms factor
#print axioms budget
#print axioms batches
#print axioms mismatch

end BOC.HeightCuts
