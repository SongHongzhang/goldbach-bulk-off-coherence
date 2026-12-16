import Mathlib

namespace BOC.HeightGrouse
open Finset

def modulus : ℕ := 33241542480794255062005345795
def residue : ℕ := 47867742232066880047611079

theorem factors : modulus = 3*5*7*11*13*17*19*31*37*41*61*73*97*109*151*241*257*331 := by
  decide

theorem unit : Nat.Coprime residue modulus ∧ residue < modulus := by
  decide +kernel

theorem period : 2^720 % modulus = 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem check : ∀ j : Fin 720,
    1 < Nat.gcd ((residue+2^j.val)%modulus) modulus ∧
    1 < Nat.gcd ((modulus-residue+2^j.val)%modulus) modulus := by
  decide +kernel

theorem reduce (j : ℕ) : 2^j % modulus = 2^(j%720) % modulus := by
  have h := Nat.mod_add_div j 720
  have e : (2:ℕ)^(j%720+720*(j/720)) % modulus = 2^(j%720) % modulus := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^720) _ modulus, period, one_pow]
    simp [modulus]
  rwa [h] at e

theorem allPowers (j : ℕ) :
    1 < Nat.gcd ((residue+2^j)%modulus) modulus ∧
    1 < Nat.gcd ((modulus-residue+2^j)%modulus) modulus := by
  have h (a : ℕ) : (a+2^j)%modulus = (a+2^(j%720))%modulus := by
    rw [Nat.add_mod, reduce, ← Nat.add_mod]
  rw [h, h (modulus-residue)]
  exact check ⟨j%720, Nat.mod_lt _ (by decide)⟩

theorem signs (D n x y t : ℤ) (h : x+y=n-t) :
    (2*x-n+D)+(2*y-n+D) = 2*(D-t) := by omega

theorem signedCost (D R B J E : ℝ) (h : D*R-D*E ≤ B*J) :
    D*R ≤ D*E+B*J := by linarith

theorem four (x y u v : ℝ) (h : x+y ≤ 0) (k : u+v ≤ 0)
    (a : 0 < x+v) (b : 0 < u+y) : False := by linarith

#print axioms factors
#print axioms unit
#print axioms period
#print axioms check
#print axioms reduce
#print axioms allPowers
#print axioms signs
#print axioms signedCost
#print axioms four

end BOC.HeightGrouse
