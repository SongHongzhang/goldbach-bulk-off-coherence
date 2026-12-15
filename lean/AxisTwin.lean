import Mathlib

namespace BOC.AxisTwin

open Finset

theorem missing (p q d B : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd : 1 < d) (hB : d ≤ B) (hpB : B < p) (hqB : B < q) : ¬ d ∣ p*q := by
  intro h
  have hr := Nat.minFac_prime (by omega : d ≠ 1)
  have ht := Nat.le_of_dvd (by omega : 0 < d) (Nat.minFac_dvd d)
  rcases hr.dvd_mul.mp (dvd_trans (Nat.minFac_dvd d) h) with h₁ | h₂
  · have := (Nat.prime_dvd_prime_iff_eq hr hp).mp h₁
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp h₂
    omega

theorem matchable (p q c e : ℝ) (hp : 0 ≤ p) (hc : 1 ≤ c)
    (h : |q-c*p| ≤ e*p) : (1-e)*p ≤ q := by
  nlinarith [(abs_le.mp h).1]

variable {ι : Type*}

theorem swap {R : Type*} [AddCommMonoid R] (s t : Finset ι)
    (f : ι → R) (x : R) (h : s.card = t.card)
    (hs : ∀ i ∈ s, f i = x) (ht : ∀ i ∈ t, f i = x) :
    ∑ i ∈ s, f i = ∑ i ∈ t, f i := by
  rw [sum_congr rfl hs, sum_congr rfl ht, sum_const, sum_const, h]

theorem row [DecidableEq ι] (s t : Finset ι) (f : ι → ℝ) (v : ℝ)
    (h : Disjoint s t) (ht : ∀ i ∈ t, f i = v) :
    ∑ i ∈ s ∪ t, (f i)^2 = ∑ i ∈ s, (f i)^2 + t.card*v^2 := by
  rw [sum_union h]
  congr 1
  calc
    _ = ∑ _i ∈ t, v^2 := sum_congr rfl (fun i hi => by rw [ht i hi])
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem minimum {α : Type*} (f g : α → ℝ) (c : ℝ) (x : α)
    (h : ∀ i, g i = f i + c) (hx : ∀ i, f x ≤ f i) :
    g x = f x + c ∧ ∀ i, g x ≤ g i := by
  refine ⟨h x, fun i => ?_⟩
  rw [h x, h i]
  exact add_le_add_left (hx i) _

theorem tilt (x y t : ℝ) (h : x=y) : (1-t)*x+(1+t)*y=x+y := by
  rw [h]
  ring

def shear (p q : ι) (u x : ι → ℤ) : ι → ℤ := x + (x p - x q) • u

theorem back (p q : ι) (u x : ι → ℤ) (hp : u p = 0) (hq : u q = 0) :
    shear p q (-u) (shear p q u x) = x := by
  ext i
  simp [shear, hp, hq]

def change (p q : ι) (u : ι → ℤ) (hp : u p = 0) (hq : u q = 0) :
    (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) where
  toFun := shear p q u
  invFun := shear p q (-u)
  left_inv := fun x => back p q u x hp hq
  right_inv := fun x => by
    simpa using back p q (-u) x (by simp [hp]) (by simp [hq])
  map_add' := by
    intro x y
    ext
    simp [shear]
    ring
  map_smul' := by
    intro c x
    ext
    simp [shear]
    ring

theorem invisible (p q : ι) (u x : ι → ℤ) (h : x p = x q) :
    shear p q u x = x := by simp [shear, h]

end BOC.AxisTwin
#print axioms BOC.AxisTwin.missing
#print axioms BOC.AxisTwin.matchable
#print axioms BOC.AxisTwin.swap
#print axioms BOC.AxisTwin.row
#print axioms BOC.AxisTwin.minimum
#print axioms BOC.AxisTwin.tilt
#print axioms BOC.AxisTwin.back
#print axioms BOC.AxisTwin.invisible
#print axioms BOC.AxisTwin.change
