import Mathlib

namespace BOC.PositiveGap
open Finset

variable {q : ℕ} [NeZero q]

theorem project (a x : ZMod q) (ha : a^2 = 1) :
    2 * (∑ χ : DirichletCharacter ℂ q with χ a = 1, χ x) =
    (if x = 1 then (q.totient : ℂ) else 0) +
    (if x = a then (q.totient : ℂ) else 0) := by
  have he : a*x = 1 ↔ x = a := by
    constructor
    · intro h
      have := congrArg (a * ·) h
      rwa [← mul_assoc, ← pow_two, ha, one_mul, mul_one] at this
    · rintro rfl
      rwa [← pow_two]
  simp only [← he]
  rw [← DirichletCharacter.sum_characters_eq ℂ x,
      ← DirichletCharacter.sum_characters_eq ℂ (a*x), ← sum_add_distrib,
      sum_filter, mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  have hc : χ a ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  rw [map_mul]
  rcases sq_eq_one_iff.mp hc with h|h
  · rw [ite_eq_left h,h]
    ring
  · simp [h, show (-1 : ℂ) ≠ 1 by norm_num]

theorem circle (r R x : ℝ) :
    (1+R)^2*(1+r^2*R^2-2*r*R*x) -
    (1+r*R)^2*(1+R^2-2*R*x) =
      2*R*(1+x)*(1-r)*(1-r*R^2) := by ring

theorem radius {t : ℝ} (ht : 0 ≤ t) :
    (1-t)*(1+t/3)^2 ≤ 1 := by
  nlinarith [sq_nonneg t, pow_nonneg ht 3]

theorem arc (r x : ℝ) :
    1+r^2-2*r*x = (1-r)^2+r*(2-2*x) := by ring

theorem tune (A B Y : ℝ) (h : B ≠ 0) :
    (A+(Y-A)/B*B)^2 = Y^2 := by
  rw [div_mul_cancel₀ _ h]
  ring

theorem reflect (z u : ℂ) (hz : z*star z = 1) :
    (u+z^2*star u)^2 = z^2*(((star z*u+z*star u).re : ℝ) : ℂ)^2 := by
  have h : (((star z*u+z*star u).re : ℝ) : ℂ) = star z*u+z*star u := by
    rw [Complex.ext_iff]
    simp [Complex.mul_im, Complex.mul_re]
    ring
  rw [h, ← mul_pow]
  congr 1
  rw [mul_add, ← mul_assoc, hz, one_mul, ← mul_assoc, pow_two]

theorem doubleZero {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 1) (h : f 1 = 0) :
    deriv (fun x => f x * f x) 1 = 0 := by
  rw [deriv_fun_mul hf hf, h]
  ring

theorem assemble {ι : Type*} (s : Finset ι) (a j p r e : ι → ℝ)
    (D I G R A : ℝ)
    (h0 : ∑ i ∈ s, a i = 0) (h1 : ∑ i ∈ s, a i*j i = 0)
    (hp : (∑ i ∈ s, a i*p i)*A = G) (hr : ∑ i ∈ s, a i*r i = R) :
    ∑ i ∈ s, a i*(D-I*j i+r i-p i*A+e i) = R-G+∑ i ∈ s, a i*e i := by
  have h : ∀ i, a i*(D-I*j i+r i-p i*A+e i) =
      a i*D-(a i*j i)*I+a i*r i-(a i*p i)*A+a i*e i := by intro i; ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_mul, h0, h1, hp, hr]
  ring

theorem width {A h d M : ℝ} (ha : 0 < A) (hh : 0 < h)
    (hd : 0 ≤ d) (hm : 0 ≤ M) (hbound : 0 ≤ -A*h*d + (1-d)*M) :
    d ≤ M/(A*h) := by
  apply (le_div_iff₀ (mul_pos ha hh)).mpr
  nlinarith [mul_nonneg hd hm]

end BOC.PositiveGap

#print axioms BOC.PositiveGap.project
#print axioms BOC.PositiveGap.circle
#print axioms BOC.PositiveGap.radius
#print axioms BOC.PositiveGap.arc
#print axioms BOC.PositiveGap.tune
#print axioms BOC.PositiveGap.reflect
#print axioms BOC.PositiveGap.doubleZero
#print axioms BOC.PositiveGap.assemble
#print axioms BOC.PositiveGap.width
