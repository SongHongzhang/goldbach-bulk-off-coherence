import Mathlib

namespace BOC.HeightSwan

open Matrix

theorem frame {R : Type} [CommRing R] (U X Y : Matrix (Fin 4) (Fin 4) R)
    (b : R) (h : U = Y * Xᵀ) (hx : Xᵀ * X = b • (1 : Matrix (Fin 4) (Fin 4) R))
    (hy : Yᵀ * Y = b • (1 : Matrix (Fin 4) (Fin 4) R)) :
    U * X = b • Y ∧ Uᵀ * Y = b • X := by
  rw [h, mul_assoc, hx, transpose_mul, transpose_transpose, mul_assoc, hy]
  simp

theorem kernelSlots (i : ℤ) (hi : 1 ≤ i) (hi' : i ≤ 3) (r s t w : ℤ)
    (hs : 0 ≤ s) (hw : 0 ≤ w) :
    (3 ≤ r ∧ 3 ≤ s+(6-i) ∧ 3 ≤ i+t ∧ 3 ≤ i+w+(6-i)) ↔
    (3 ≤ r ∧ 3-i ≤ t) := by omega

theorem dualSlots (i a : ℤ) (ha : 0 ≤ a) (hai : a ≤ i) :
    (3-a)-(3-i) = i-a ∧ 3+a-i = 3-(i-a) ∧
    0 ≤ i-a ∧ i-a ≤ i ∧ 3+a+(3-a) = 6 := by omega

theorem polar (x y u v : ℤ) :
    (x+u)*(y+v)-x*y-u*v = x*v+u*y := by ring

theorem isolate {p i a : ℕ} (ha : a ≤ i) (hp : 0 < p) (y : ℕ) :
    p^i ∣ p^a*y ↔ p^(i-a) ∣ y := by
  conv_lhs => lhs; rw [← Nat.add_sub_of_le ha, pow_add]
  exact mul_dvd_mul_iff_left (by positivity)

theorem contentEntry (a b x y z w e f g h : ℤ) :
    (w*(a*b*e)-(a*y)*(b*g), w*(a*f)-(a*y)*h,
     (a*b*x)*(b*g)-(b*z)*(a*b*e), (a*b*x)*h-(b*z)*(a*f)) =
    (a*b*(w*e-y*g), a*(w*f-y*h), a*b^2*(x*g-z*e), a*b*(x*h-z*f)) := by
  simp only [Prod.mk.injEq]
  constructor
  · ring
  · constructor
    · ring
    · constructor <;> ring

theorem counting (n r c l t : ℝ) (hc : 0 ≤ c) (ht : 0 < t)
    (hr : r ≤ n/t) (hr' : n/t < r+1) :
    0 ≤ (n*c-l) - (r*c*t-l) ∧ (n*c-l) - (r*c*t-l) ≤ t*c := by
  rw [le_div_iff₀ ht] at hr
  rw [div_lt_iff₀ ht] at hr'
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hr hc]
  · nlinarith [mul_le_mul_of_nonneg_right hr'.le hc]

theorem score (d L W M e t J : ℝ) (hd : 0 < d)
    (h : d*L ≤ d*(1/2304-M)) (hw : W = -L)
    (he : |e| ≤ 1/4608) (ht : t ≤ 1/2^21) (hj : J = W-M-t+e) :
    -1/1152 ≤ J := by
  have h' := le_of_mul_le_mul_left h hd
  linarith [(abs_le.mp he).1]

#print axioms frame
#print axioms kernelSlots
#print axioms dualSlots
#print axioms polar
#print axioms isolate
#print axioms contentEntry
#print axioms counting
#print axioms score

end BOC.HeightSwan
