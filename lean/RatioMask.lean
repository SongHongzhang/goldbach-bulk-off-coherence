import Mathlib

namespace BOC.RatioMask

open Finset

theorem expand {P : ℕ} [NeZero P] (s : Finset (ZMod P)) (w : ZMod P → ℂ)
    (hs : ∀ a ∈ s, IsUnit a) (b : ZMod P) :
    ∑ ψ : DirichletCharacter ℂ P, (∑ a ∈ s, w a * ψ a⁻¹) * ψ b =
      if b ∈ s then w b * P.totient else 0 := by
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  calc
    _ = ∑ a ∈ s, w a * (if a = b then (P.totient : ℂ) else 0) := by
      refine sum_congr rfl fun a ha => ?_
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hs a ha)]
    _ = _ := by simp [mul_ite]

theorem noPrincipal {P : ℕ} [Fact P.Prime] (s : Finset (ZMod P)) (w : ZMod P → ℂ)
    (hs : ∀ a ∈ s, IsUnit a) (hw : ∑ a ∈ s, w a = 0) :
    ∑ a ∈ s, w a * (1 : DirichletCharacter ℂ P) a⁻¹ = 0 := by
  refine Eq.trans (sum_congr rfl fun a ha => ?_) hw
  rw [MulChar.one_apply (hs a ha).inv, mul_one]

theorem ratio {F : Type*} [Field F] {v t m k : F}
    (hv : v ≠ 0) (ht : t ≠ 0) (hm : m ≠ 0) :
    1-v/t = 1-k*v/m ↔ m = k*t := by
  rw [sub_right_inj, div_eq_div_iff ht hm, mul_comm k v, mul_assoc, mul_right_inj' hv]

theorem swap {F : Type*} [Field F] {v t : F} (ht : t ≠ 0) (h : v-t ≠ 0) :
    (1-v/t)*(1-v/(v-t)) = 1 := by
  field_simp
  ring

theorem lift {P a b : ℕ} (ha : a < P) (hb : b < P)
    (h : a ≡ b [MOD P]) : a = b := by
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem plus {P v t m k : ℕ} (hp : 3*v < P) (ht : t < v)
    (hm : 2*m < 3*v) (hk : 0 < k) (hk' : k ≤ 2)
    (hodd : Odd m) (h : m ≡ k*t [MOD P]) : k = 1 ∧ t = m := by
  obtain ⟨z,hz⟩ := hodd
  have hkt := Nat.mul_le_mul_right t hk'
  have := lift (by omega : m < P) (by omega : k*t < P) h
  interval_cases k <;> simp_all
  omega

theorem forward {P v t l m : ℕ} (hp : 3*v < P) (ht : t < v)
    (hm : 2*m < 3*v) (h : m ≡ t [MOD P]) (hd : m = l+v) : False := by
  have := lift (by omega : m < P) (by omega : t < P) h
  omega

theorem backward {P v t m : ℕ} (hp : 3*v < P) (ht : t < v)
    (hm : 2*m < 3*v) (hm' : 0 < m) (h : m+t ≡ 0 [MOD P]) : False := by
  have := lift (by omega : m+t < P) (by omega : 0 < P) h
  omega

theorem balance {v : ℝ} (hv : 2 < v) :
    v/2 + (v/2-1)*(-v/(v-2)) = 0 := by
  have h : 0 < v-2 := by linarith
  field_simp
  ring

theorem splitSign (s e a b : ℝ) (hs : s^2 = 1) :
    2*s*((a+s*e*b)/2) = s*a+e*b := by
  linear_combination e*b*hs

end BOC.RatioMask
#print axioms BOC.RatioMask.expand
#print axioms BOC.RatioMask.noPrincipal
#print axioms BOC.RatioMask.ratio
#print axioms BOC.RatioMask.swap
#print axioms BOC.RatioMask.lift
#print axioms BOC.RatioMask.plus
#print axioms BOC.RatioMask.forward
#print axioms BOC.RatioMask.backward
#print axioms BOC.RatioMask.balance
#print axioms BOC.RatioMask.splitSign
