import Mathlib

namespace BOC.HeightTwo

def cut (x : ℕ) : Bool :=
  [7,25,42,52,30,45,51].contains x

set_option maxHeartbeats 4000000 in
theorem incomparable : ∀ c d : Fin 64, cut c.val = true → cut d.val = true →
    c.val &&& d.val = c.val → c = d := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem erase : ∀ c : Fin 64, ∀ e : Fin 6, cut c.val = true →
    c.val &&& 2^e.val = 2^e.val → cut (c.val - 2^e.val) = false := by
  decide +kernel

theorem share (x : ℕ) (h : 1 ≤ x) : 8 ≤ (8:ℕ)^x := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 8) h

theorem reserve (a d : ℝ) (h : a ≤ d + 6*(d/8)) : a ≤ 7*d/4 := by
  linarith

theorem inner (p q l : ℕ) (h : q * (8*l) ≤ p) : q * 8 * l ≤ p := by
  simpa only [mul_assoc] using h

theorem outer (q p : ℕ) (d : ℕ) (hd : 1 ≤ d) (h : 8*p ≤ q) : 8*p ≤ q*d := by
  exact h.trans (Nat.le_mul_of_pos_right _ hd)

theorem small (x y : ℝ) (hy : 0 ≤ y) (h : x < 8) :
    y*x ≤ 8*y := by nlinarith

theorem cost (x : ℝ) (hx : 0 ≤ x) (h : 4*99*7*8^5*x ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    99*7*8^5*x^m ≤ 1/4 := by
  have ht := pow_le_pow_of_le_one hx (show x ≤ 1 by linarith) hm
  rw [pow_one] at ht
  linarith

theorem classes : (64-7) + 7*6 = (99 : ℕ) := by decide

theorem pair (a b d : ℝ) (ha : a ≤ 7*d/4) (hb : b ≤ d/4) :
    a+b ≤ 2*d := by linarith


theorem signBound (u : ℝ) (b : ℕ) (hb : 0 < b)
    (hp : 0 < 8*(b:ℝ)+u)
    (h : ((8*(b:ℝ)-u)/(8*(b:ℝ)+u))^b ≤ 2) : -4 ≤ u := by
  by_contra! hu
  have hv : 0 < (b:ℝ) := by exact_mod_cast hb
  have ht : 1+(b:ℝ)⁻¹ < (8*(b:ℝ)-u)/(8*(b:ℝ)+u) := by
    rw [show 1+(b:ℝ)⁻¹ = ((b:ℝ)+1)/b by field_simp, div_lt_div_iff₀ hv hp]
    nlinarith
  have hz := pow_lt_pow_left₀ ht (by positivity) hb.ne'
  have hd := one_add_mul_le_pow (show -2 ≤ (b:ℝ)⁻¹ by
    linarith [inv_pos.mpr hv]) b
  rw [mul_inv_cancel₀ hv.ne'] at hd
  linarith

#print axioms signBound
#print axioms incomparable
#print axioms erase
#print axioms share
#print axioms reserve
#print axioms inner
#print axioms outer
#print axioms small
#print axioms cost
#print axioms classes
#print axioms pair

end BOC.HeightTwo
