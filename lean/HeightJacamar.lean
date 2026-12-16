import Mathlib
namespace BOC.HeightJacamar
open Finset

theorem reduce {a b f W : ℕ} (h : W = f*b) (hu : W ∣ a) :
    b ∣ a/f := by
  obtain ⟨k,hk⟩ := hu
  by_cases hf : f = 0
  · simp [hf]
  rw [hk,h,mul_assoc,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hf)]
  exact dvd_mul_right _ _

theorem cancelStep {a b m : ℕ} (h : a.Coprime b) (u : a ∣ m)
    (w : b ∣ m) : a*b ∣ m := h.mul_dvd_of_dvd_of_dvd u w

theorem shared {p v x y : ℕ} (h : x+y=v) (hv : p ∣ v) : p ∣ x ↔ p ∣ y := by
  rw [← h] at hv
  exact ⟨fun e => (Nat.dvd_add_iff_right e).mpr hv,
    fun e => (Nat.dvd_add_iff_left e).mpr hv⟩

theorem localError (d g p : ℝ) (hp : 0 < p) (u : g ≤ d) :
    g/Real.sqrt p ≤ d/Real.sqrt p := by gcongr

theorem binomialStep (j k : ℕ) (h : k ≤ j) :
    j.factorial ≤ (j-k).factorial * j^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u := ih (by omega)
    rw [show j-k=j-(k+1)+1 by omega, Nat.factorial_succ] at u
    calc
      _ ≤ _ := u
      _ ≤ j * (j-(k+1)).factorial * j^k := by gcongr; omega
      _ = _ := by rw [pow_succ]; ring

theorem median (A t r s : ℝ) (hr : 0 ≤ r) (hs : r ≤ s) :
    A*r ≤ r*|A-t|+s*|t| := by
  have h : A ≤ |A-t|+|t| := by linarith [le_abs_self (A-t),le_abs_self t]
  nlinarith [mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_right hs (abs_nonneg t)]

theorem twoBlocks (a b x y : ℂ) :
    a*Complex.exp (x-y)-b*Complex.exp x-(a-b) =
    a*(Complex.exp (x-y)-1)-b*(Complex.exp x-1) := by ring

theorem massLimit :
    Real.log 6 - Real.log (3/2) = Real.log 4 := by
  rw [← Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem direction (s a b e : ℝ) (hx : b ≤ s/2) (he : 2*e ≤ s)
    (ha : s ≤ a) : 0 ≤ a-b-e := by linarith

#print axioms reduce
#print axioms cancelStep
#print axioms shared
#print axioms localError
#print axioms binomialStep
#print axioms median
#print axioms twoBlocks
#print axioms massLimit
#print axioms direction
end BOC.HeightJacamar
