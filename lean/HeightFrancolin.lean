import Mathlib

namespace BOC.HeightFrancolin

theorem doubleFlag (a b p : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (hp : 2 < p) :
    a % p = 2*b % p ↔ a = 0 ∧ b = 0 := by
  rw [Nat.mod_eq_of_lt (show a < p by omega), Nat.mod_eq_of_lt (show 2*b < p by omega)]
  omega

theorem sameSum (a b c d p : ℕ) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1) (hp : 2 < p)
    (hs : (a=b ∧ c=d) ∨ (a+b ≤ 1 ∧ c+d ≤ 1)) :
    (a+b+c) % p = (2*d) % p ↔ a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  rw [Nat.mod_eq_of_lt (show 2*d < p by omega)]
  by_cases h : a+b+c < p
  · rw [Nat.mod_eq_of_lt h]
    omega
  have e : a+b+c = p := by omega
  rw [e, Nat.mod_self]
  omega

theorem extra (a b : ℕ) (h : a+b=1) :
    (a+b+1) % 3 = (2*1) % 3 := by rw [h]

theorem oppositeSign : (1+2) % 3 = 0 ∧ (1:ℕ) % 3 ≠ (2*1) % 3 := by decide

theorem pairing {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i ∈ s, f i)*(∑ j ∈ t, g j) = ∑ i ∈ s, ∑ j ∈ t, f i * g j := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _

theorem direction (r a e g : ℝ) :
    (r-a-g)+(r^2-(a*r+e)-g*r) = (1+r)*(r-a-g)-e := by ring

theorem sufficesBound (r b e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e)
    (h : 0 ≤ (1+r)*b-e) : 0 ≤ b := by
  by_contra! hn
  nlinarith

theorem obstruction (budget cost : ℝ) (hb : budget ≤ 8/2304)
    (hc : 1/8 ≤ cost) : budget-cost ≤ -(1/10) := by linarith

#print axioms doubleFlag
#print axioms sameSum
#print axioms extra
#print axioms oppositeSign
#print axioms pairing
#print axioms direction
#print axioms sufficesBound
#print axioms obstruction
end BOC.HeightFrancolin
