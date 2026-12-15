import Mathlib

namespace BOC.AxisGate

open Finset

theorem orbit {ι κ : Type*} (s : Finset ι) (g : Finset κ) (a : ι → κ → ℝ)
    (b c : ℝ) (h : ∀ i ∈ s, ∑ j ∈ g, a i j = b)
    (k : ∀ j ∈ g, ∑ i ∈ s, a i j ≤ c) :
    s.card * b ≤ g.card * c := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ g, a i j := by
      rw [sum_congr rfl h]
      simp
    _ = ∑ j ∈ g, ∑ i ∈ s, a i j := sum_comm
    _ ≤ ∑ _j ∈ g, c := sum_le_sum k
    _ = _ := by simp

theorem cancel {ι : Type*} (s : Finset ι) (f : ι → ZMod 2)
    (g : ι → ι) (hs : ∀ x ∈ s, g x ∈ s) (hi : ∀ x ∈ s, g (g x) = x)
    (hn : ∀ x ∈ s, g x ≠ x) (h : ∀ x ∈ s, f (g x) = f x) :
    ∑ x ∈ s, f x = 0 := by
  refine sum_involution (fun x _ => g x) ?_ ?_ hs hi
  · intro x hx
    rw [h x hx]
    have hh : (2 : ZMod 2) = 0 := by decide
    rw [← two_mul, hh, zero_mul]
  · exact fun x hx _ => hn x hx

theorem dimension (n r d q z : ℕ) (h : n * (r-d) ≤ r*z)
    (hz : z + q = n) : r*q ≤ n*d := by
  rw [Nat.mul_sub] at h
  have e := Nat.sub_le_iff_le_add.mp h
  rw [← hz] at e ⊢
  nlinarith

theorem interior (p m z : ℝ) (hd : 0 < p+m) (hz : 0 < 1+z) :
    z/(1+z) ≤ m/(p+m) ↔ p*z ≤ m := by
  rw [div_le_div_iff₀ hz hd]
  constructor <;> intro h <;> nlinarith

theorem diagonal (p m z : ℝ) (hm : 0 ≤ m) (hp : 0 ≤ p) (hz : 0 ≤ z) :
    (p+m)*(1+z) - (Real.sqrt p + Real.sqrt (m*z))^2 =
      (Real.sqrt (p*z)-Real.sqrt m)^2 := by
  rw [Real.sqrt_mul hp, Real.sqrt_mul hm]
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hm, Real.sq_sqrt hz,
    congrArg (fun x : ℝ => x*z) (Real.sq_sqrt hp),
    congrArg (fun x : ℝ => x*z) (Real.sq_sqrt hm),
    congrArg (fun x : ℝ => (Real.sqrt p)^2*x) (Real.sq_sqrt hz),
    congrArg (fun x : ℝ => (Real.sqrt m)^2*x) (Real.sq_sqrt hz)]

theorem flat (p m z : ℝ) (hm : 0 ≤ m) (hp : 0 ≤ p) (hz : 0 ≤ z) :
    (p+m)*(1+z) - (if p*z ≤ m then (p+m)*(1+z)
      else (Real.sqrt p + Real.sqrt (m*z))^2) =
      (max (Real.sqrt (p*z)-Real.sqrt m) 0)^2 := by
  split
  next h => rw [max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt h))]; ring
  next h =>
    rw [max_eq_left (sub_nonneg.mpr (Real.sqrt_le_sqrt (le_of_not_ge h)))]
    exact diagonal p m z hm hp hz

theorem threshold (p m z : ℝ) (hm : 0 ≤ m) :
    (max (Real.sqrt (p*z)-Real.sqrt m) 0)^2 = 0 ↔ p*z ≤ m := by
  have h : (0 : ℝ) ≤ max (Real.sqrt (p*z)-Real.sqrt m) 0 := le_max_right _ _
  have zz : ∀ t : ℝ, 0 ≤ t → (t = 0 ↔ t ≤ 0) := fun _ ht => ⟨fun e => e.le, fun g => le_antisymm g ht⟩
  rw [sq_eq_zero_iff, zz _ h, max_le_iff, and_iff_left le_rfl,
    sub_nonpos, Real.sqrt_le_sqrt_iff hm]

end BOC.AxisGate
#print axioms BOC.AxisGate.orbit
#print axioms BOC.AxisGate.cancel
#print axioms BOC.AxisGate.dimension
#print axioms BOC.AxisGate.interior
#print axioms BOC.AxisGate.diagonal
#print axioms BOC.AxisGate.flat
#print axioms BOC.AxisGate.threshold
