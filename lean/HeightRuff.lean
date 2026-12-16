import Mathlib
namespace BOC.HeightRuff

open Finset

def chi (x : ZMod 17) : ℤ :=
  if x = 0 then 0 else if x ∈ ({1,2,4,8,9,13,15,16} : Finset (ZMod 17)) then 1 else -1

set_option maxHeartbeats 800000 in
theorem character : ∀ x y : ZMod 17, chi (x*y) = chi x * chi y := by
  decide

theorem subgroup : chi 2=1 ∧ chi (-1)=1 ∧ chi 3 = -1 ∧ (2:ZMod 17)^4 = -1 := by
  decide

theorem signs (a b : ℤ) (ha : a*a=1) (hb : a*b = -1) : b = -a := by
  linear_combination a*hb - b*ha

theorem coset {G : Type*} [Group G] (χ ψ : G →* ℂ) (u : G)
    (hu : χ u = -1) (h : ∀ x, χ x = 1 ∨ χ x = -1)
    (he : ∀ x, χ x = -1 → ψ x = -1) : ψ = χ := by
  ext x
  rcases h x with hx|hx
  · have t := he (u*x) (by rw [map_mul, hu, hx, mul_one])
    rw [map_mul, he u hu] at t
    rw [hx]
    linear_combination -t
  exact (he x hx).trans hx.symm

theorem phaseLoss (x y p : ℝ) (hz : x^2+y^2=1) :
    (p+1)^2-((p-x)^2+y^2)=2*p*(1+x) := by
  linear_combination -hz

theorem forced (p : ℝ) (hp : 0 < p) :
    (1/p)/(1+1/p)=1/(p+1) := by
  field_simp

theorem orthogonal {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (z : ℂ) (hz : z ≠ 1) (h : ∑ i ∈ s, z*f i = ∑ i ∈ s, f i) :
    ∑ i ∈ s, f i = 0 := by
  rw [← mul_sum] at h
  apply (mul_eq_zero.mp (show (z-1)*(∑ i ∈ s, f i)=0 by
    rw [sub_mul, h, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hz)

theorem channel (t : ℝ) (ht : 0 < t) : 0 < 2*t/(15*16) := by positivity

#print axioms character
#print axioms subgroup
#print axioms signs
#print axioms coset
#print axioms phaseLoss
#print axioms forced
#print axioms orthogonal
#print axioms channel
end BOC.HeightRuff
