import Mathlib

namespace BOC.BitSat

def b (t i : ℕ) : ℕ := (t / 2^i) % 2

def q (t : ℕ) : ℕ := b t 0*b t 5 + b t 1*b t 4 + b t 2*b t 3

def X : List ℕ := (List.range 64).filter (fun t => q t % 2 == 1)

theorem size : X.length = 28 := by decide +kernel

theorem lift :
    ∀ t : Fin 64, t.val ∈ X →
      4 * q t.val = 4 + 8 * (if t.val = 63 then 1 else 0) := by
  decide +kernel

theorem top : 63 ∈ X ∧ X.Nodup := by decide +kernel

def high (p : ℕ) : Prop := Nat.Prime p ∧ p ≤ 144 ∧ 152 < p^3

instance (p : ℕ) : Decidable (high p) := by unfold high; infer_instance

theorem actual : ∀ t : Fin 64, t.val ∈ X →
    high (137 - 2*t.val) ∨ high (15 + 2*t.val) := by
  decide +kernel

theorem reflect (t : Fin 64) :
    (137 - 2*t.val) + (15 + 2*t.val) = 152 ∧
    137 - 2*t.val - 10 = 1 + 2 * (63 - t.val) := by omega

theorem carry (a b : ℤ) :
    (a+b)*(a+b-1) = a*(a-1)+b*(b-1)+2*a*b := by ring

theorem parity (a : ℤ) : (2*a)*(2*a-1) - 2*a = 4*a*(a-1) := by ring

theorem witness (a b c : ZMod 2) (hab : a+b = 0) (hbc : b+c = 0) :
    a = b ∧ b = c := by
  have two : (2:ZMod 2) = 0 := by decide
  constructor
  · linear_combination hab - b*two
  · linear_combination hbc - c*two

#print axioms size
#print axioms lift
#print axioms top
#print axioms actual
#print axioms reflect
#print axioms carry
#print axioms parity
#print axioms witness
end BOC.BitSat
