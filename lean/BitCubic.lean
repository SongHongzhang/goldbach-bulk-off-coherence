import Mathlib

namespace BOC.BitCubic

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem cubePair (x y : K) :
    x^3 + y^3 = (x+y)^3 - 3*x*y*(x+y) := by ring

theorem recover {x y u v : K} (h : x ≠ y) (a : x+y = u+v)
    (b : x^3+y^3 = u^3+v^3) : x = u ∧ y = v ∨ x = v ∧ y = u := by
  have two : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have nz : x + y ≠ 0 := by
    intro e
    apply h
    linear_combination e - y*two
  have three : (3:K) = 1 := by linear_combination two
  rw [cubePair, cubePair, three, ← a] at b
  have eq : x*y = u*v := by
    apply mul_right_cancel₀ nz
    linear_combination -b
  have roots : (x-u)*(x-v) = 0 := by linear_combination x*a - eq
  rcases mul_eq_zero.mp roots with h1 | h1
  · left
    constructor
    · exact sub_eq_zero.mp h1
    · linear_combination a - h1
  · right
    constructor
    · exact sub_eq_zero.mp h1
    · linear_combination a - h1

theorem flip (u d : K) :
    (u+d)^3 = u^3 + d*u^2 + d^2*u + d^3 := by
  have two : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination (u*d^2+u^2*d)*two

theorem additiveSq (x y : K) : (x+y)^2 = x^2+y^2 := by
  have two : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  linear_combination (x*y)*two

theorem reflect {r s d u v M T n a p q : ℤ}
    (h : 2*a+n=M*T) (hp : p+a=r+u*M) (hq : q+a=s+v*M)
    (hr : s=M-r+d) (hv : v=T-1-u) : p+q=n+d := by
  linear_combination hp + hq + hr + M*hv - h

theorem cross {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (A B : Submodule (ZMod 2) V) :
    Module.finrank (ZMod 2) (A ⊔ B : Submodule (ZMod 2) V) +
      Module.finrank (ZMod 2) (A ⊓ B : Submodule (ZMod 2) V) =
      Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B :=
  Submodule.finrank_sup_add_finrank_inf_eq A B

theorem scale (a b r : ℝ) :
    2*((r+a)/2-(r+b)/2) = a-b := by ring

theorem binary {a b : ℕ} (ha : a ≤ 1) (h : b = a) :
    2^a - 1 = b := by
  subst b
  interval_cases a <;> decide

#print axioms cubePair
#print axioms recover
#print axioms flip
#print axioms additiveSq
#print axioms reflect
#print axioms cross
#print axioms scale
#print axioms binary
end BOC.BitCubic
