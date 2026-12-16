import Mathlib

namespace BOC.HeightKestrel

open Finset

theorem path (p q r s u v w n : ℕ) (h₁ : p+r = u) (h₂ : s+r = v)
    (h₃ : s+q = w) (h : v+n = u+w) : p+q = n := by omega

theorem bridge (p q u v w n : ℕ) (h₁ : p ≤ u) (h₂ : q ≤ w)
    (h : v+n = u+w) (he : p+q = n) : (w-q)+(u-p) = v := by omega

theorem labels (p q r s t z u w : ℕ) (h₁ : p+r = u) (h₂ : p+t = u)
    (h₃ : s+q = w) (h₄ : z+q = w) : r = t ∧ s = z := by omega

theorem carry (x y m : ℕ) (hx : x < m) (hy : y < m) :
    x+y = (x+y)%m ∨ x+y = (x+y)%m + m := by
  by_cases h : x+y < m
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · have hm := Nat.mod_eq_sub_mod (le_of_not_gt h)
    rw [hm, Nat.mod_eq_of_lt (show x+y-m < m by omega)]
    omega

theorem line {F : Type*} [Field F] (i j : F) (h : i ≠ j) :
    Function.Bijective (fun z : F × F => (z.1+i*z.2, z.1+j*z.2)) := by
  have hn : i-j ≠ 0 := sub_ne_zero.mpr h
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ hxy
    simp only [Prod.mk.injEq] at hxy
    have hy : y = v := by
      apply mul_left_cancel₀ hn
      linear_combination hxy.1 - hxy.2
    exact Prod.ext (show x = u by linear_combination hxy.1 - i*hy) hy
  · rintro ⟨x,y⟩
    refine ⟨(x-i*((x-y)/(i-j)), (x-y)/(i-j)), ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · ring
    · field_simp
      ring

theorem noHit (p mu : ℝ) (hm : 8 ≤ mu)
    (hv : p*mu^2 ≤ mu) : p ≤ 1/8 := by
  have hp : 0 < mu := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < mu^2 by positivity)
  nlinarith

theorem miss {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ℝ)
    (hv : ∑ i ∈ s, (x i - m)^2 ≤ s.card*m) :
    ((s.filter fun i => x i = 0).card : ℝ)*m^2 ≤ s.card*m := by
  calc
    _ = ∑ _i ∈ s.filter (fun i => x i = 0), m^2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ s.filter (fun i => x i = 0), (x i-m)^2 := by
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.mp hi).2]
      ring
    _ ≤ _ := le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro i _ _
      exact sq_nonneg _)) hv

theorem localWeight (d c : ℝ) :
    c*(1+1/25)+(2*d-2*c)/5=2*d/5+(16/25)*c := by ring

theorem sufficient (c u m j : ℝ) (hu : u ≤ c) (he : c-m-j ≤ 1/4608)
    (h : m-1/2304 ≤ u) : -(1/1152) ≤ j := by linarith

#print axioms path
#print axioms bridge
#print axioms labels
#print axioms carry
#print axioms line
#print axioms noHit
#print axioms miss
#print axioms localWeight
#print axioms sufficient

end BOC.HeightKestrel
