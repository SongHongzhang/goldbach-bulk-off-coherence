import Mathlib
namespace BOC.HeightBrambling
open Finset

theorem shortTriple (a b c d X : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : a*b*c*d ≤ X) (u : a ≤ d) (v : b ≤ d) (w : c ≤ d) :
    (a*b*c)^4 ≤ X^3 := by
  have e : a*b*c ≤ d^3 := by rw [pow_succ, pow_two]; gcongr
  calc
    _ = (a*b*c)^3*(a*b*c) := by ring
    _ ≤ (a*b*c)^3*d^3 := by gcongr
    _ = (a*b*c*d)^3 := by ring
    _ ≤ _ := by gcongr

theorem divisor (k : ℕ) : 6*(k+1)^2 ≤ (k+1)*(k+2)*(k+3) := by
  have h : k ≤ k^3 := by
    by_cases e : k = 0
    · simp [e]
    exact Nat.le_self_pow (by decide) k
  nlinarith

theorem remove (a b c : ℕ) (h : a.Coprime c) (v : a*b ≡ a [MOD c]) :
    b ≡ 1 [MOD c] := by
  apply Nat.ModEq.cancel_left_of_coprime h.symm
  simpa using v

theorem tailPower (x H Q : ℝ) (h : H^2 < x^11)
    (e : Q ≤ H^2) : Q < x^11 := lt_of_le_of_lt e h

theorem gain (u v w e K C : ℝ) (h : u-v ≤ K-C*w) (hc : 0 ≤ C) (hw : e ≤ w) :
    v-u ≥ C*e-K := by nlinarith

theorem move (n m s x y a b e : ℝ) (h : m+s=n) (g : 0 ≤ m)
    (hn : |x-n*a| ≤ e) (hm : |y-m*b| ≤ e) (hb : b ≤ a+e) :
    s*a-(2+m)*e ≤ x-y := by
  subst n
  nlinarith [(abs_le.mp hn).1, (abs_le.mp hm).2,mul_le_mul_of_nonneg_left hb g]

theorem enough (u v x y a s e : ℝ) (hs : 0 ≤ s) (hn : |u-x| ≤ e)
    (hm : |v-y| ≤ e) (g : s*a + 2*e ≤ x-y) :
    s*(a-1/2304) ≤ u-v := by
  linarith [(abs_le.mp hn).1, (abs_le.mp hm).2]

theorem allGood (r δ : ℝ) (hr : 0 ≤ r) (h : r^2 ≤ δ) (hd : δ < 1) :
    r < 1 := by nlinarith

#print axioms shortTriple
#print axioms divisor
#print axioms remove
#print axioms tailPower
#print axioms gain
#print axioms move
#print axioms enough
#print axioms allGood
end BOC.HeightBrambling
