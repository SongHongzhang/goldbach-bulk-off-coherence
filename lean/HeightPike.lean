import Mathlib

namespace BOC.HeightPike

open Finset

theorem extremes (x b k : ℤ) (hb : 0 < b) (hx : |x| ≤ b) (he : 2*x = k*b)
    (ho : Odd b) : x = -b ∨ x = 0 ∨ x = b := by
  have hu : k ≤ 2 := by
    apply le_of_mul_le_mul_right _ hb
    linarith [(abs_le.mp hx).2]
  have hl : -2 ≤ k := by
    apply le_of_mul_le_mul_right _ hb
    linarith [(abs_le.mp hx).1]
  obtain ⟨l, hl'⟩ := ho
  interval_cases k <;> omega

theorem realPart (a b c d w x y z : ℤ) :
    a*w-b*(-x)-c*(-y)-d*(-z) = a*w+b*x+c*y+d*z := by ring

theorem coordinates (a x y z : ℤ) :
    (a^2+x^2-y^2-z^2)^2+(2*(x*y+a*z))^2+(2*(x*z-a*y))^2 =
      (a^2+x^2+y^2+z^2)^2 := by ring

theorem transport (a b c p : ℤ) (h : a^2*p+b*c = -p) (hg : IsCoprime p c) :
    p ∣ b := by
  have hbc : p ∣ b*c := ⟨-1-a^2, by linear_combination h⟩
  obtain ⟨x,y,hxy⟩ := hg
  obtain ⟨z,hz⟩ := hbc
  refine ⟨b*x+y*z, ?_⟩
  linear_combination -b*hxy + y*hz

theorem noDouble {K : Type} [Field K] (u v : K) (h : (2:K) ≠ 0)
    (hu : u^2 = -1) (hv : v^2 = -1) (hc : u*v = -(v*u)) : False := by
  have hu' : u ≠ 0 := by intro he; simp [he] at hu
  have hv' : v ≠ 0 := by intro he; simp [he] at hv
  exact mul_ne_zero (mul_ne_zero h hu') hv' (by linear_combination hc)

theorem totalLoss {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 ∧ 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨hle, hsum⟩ := ih hs
    obtain ⟨ha0, ha1⟩ := h a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha]
    constructor
    · simpa using (mul_le_mul_of_nonneg_left hle ha0).trans (by simpa using ha1 : f a * 1 ≤ 1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hle)]

theorem common {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) {k : ι} (hk : k ∈ s) :
    f k ≤ ∑ i ∈ s, f i := single_le_sum h hk

theorem score (W M E T J : ℝ) (hw : M - 1/2304 ≤ W)
    (he : |E| ≤ 1/4608) (ht : T ≤ 1/2^21) (hj : J = W - M - T + E) :
    -1/1152 ≤ J := by linarith [(abs_le.mp he).1]

#print axioms extremes
#print axioms realPart
#print axioms coordinates
#print axioms transport
#print axioms noDouble
#print axioms totalLoss
#print axioms common
#print axioms score

end BOC.HeightPike
