import Mathlib

namespace BOC.PoissonGap
open Polynomial

theorem inverseGap {m l : ℕ} (hm : m ≤ l)
    (f g : PowerSeries ℝ) (hi : f * g = 1) :
    X ^ m ∣ PowerSeries.trunc l f * PowerSeries.trunc m g - (1 : ℝ[X]) := by
  refine X_pow_dvd_iff.mpr fun d hd => ?_
  have h := PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc₂ f g (lt_of_lt_of_le hd hm) hd
  rw [hi, ← Polynomial.coe_mul, Polynomial.coeff_coe] at h
  rw [coeff_sub, ← h, PowerSeries.coeff_one, coeff_one]
  simp

theorem preserve {m l : ℕ} (hm : m ≤ l) (s v a b r : ℝ[X])
    (h : X ^ m ∣ s*v-1) (hr : X ^ m ∣ r) :
    X ^ m ∣ ((s-X^l*b)*(v+X^m*a)+r)^2-1 := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨t, ht⟩ := hr
  obtain ⟨u, hu⟩ := pow_dvd_pow (X : ℝ[X]) hm
  let y := (s-X^l*b)*(v+X^m*a)+r
  have he : y-1 = X^m*(p-u*b*v+(s-X^l*b)*a+t) := by
    dsimp [y]
    rw [ht, hu]
    linear_combination hp
  use (p-u*b*v+(s-X^l*b)*a+t)*(y+1)
  rw [← mul_assoc, ← he]
  change y^2-1 = _
  ring

theorem coefficients {m : ℕ} {p : ℝ[X]} (hp : X^m ∣ p-1) (d : ℕ) (hd : d < m) :
    p.coeff d = if d = 0 then 1 else 0 := by
  have h := X_pow_dvd_iff.mp hp d hd
  rwa [coeff_sub, sub_eq_zero, coeff_one] at h

theorem slope {x y : ℝ} (hy : |y| ≤ x/2) : x/2 ≤ x+y := by
  linarith [(abs_le.mp hy).1]

theorem solve {x y c : ℝ} (hx : 0 < x) (hy : |y| ≤ x/2)
    (z : ℝ) : (c + (z-c)/(x+y)*(x+y))^2 = z^2 := by
  have h := slope hy
  rw [div_mul_cancel₀ _ (by linarith : x+y ≠ 0)]
  ring

theorem mass {ε β h b w : ℝ} (hp : 0 < ε+β) (hh : 0 < h)
    (hx : -b ≤ -β*h*w+ε*h*(1-w)) :
    w ≤ (ε+b/h)/(ε+β) := by
  apply (le_div_iff₀ hp).mpr
  rw [← sub_le_iff_le_add', le_div_iff₀ hh]
  linarith

theorem aliasBound {m j : ℕ} {q A : ℝ} (h : m ≤ j)
    (hl : 0 ≤ q) (hu : q ≤ 1) (ha : 0 ≤ A) :
    A*q^j ≤ A*q^m := by
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl hu h) ha

theorem residual {x y e η : ℝ} (hy : -(1:ℝ)/1152+η ≤ y)
    (he : |e| ≤ η) (hx : x = y+e) : -(1:ℝ)/1152 ≤ x := by
  linarith [(abs_le.mp he).1]

end BOC.PoissonGap

#print axioms BOC.PoissonGap.inverseGap
#print axioms BOC.PoissonGap.preserve
#print axioms BOC.PoissonGap.coefficients
#print axioms BOC.PoissonGap.slope
#print axioms BOC.PoissonGap.solve
#print axioms BOC.PoissonGap.mass
#print axioms BOC.PoissonGap.aliasBound
#print axioms BOC.PoissonGap.residual
