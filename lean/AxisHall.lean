import Mathlib

namespace BOC.AxisHall

open Finset

theorem pivot (x y z c : ℝ) (hc : y - x ≤ c)
    (hz : 0 ≤ z) (hh : x < y → c ≤ z) : -x ≤ z-y := by
  rcases lt_or_ge x y with h|h
  · linarith [hh h]
  · linarith

theorem count (n d u v : ℕ) (h : n = d ∨ n = d + 1)
    (hd : v = d) (hn : u = n) : u-v ≤ 1 := by omega

theorem mixture {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (f : ι → κ → ℝ) (w : ι → ℝ) :
    ∑ j ∈ u, ∑ i ∈ s, w i * f i j = ∑ i ∈ s, w i * ∑ j ∈ u, f i j := by
  rw [sum_comm]
  simp only [mul_sum]

theorem cut {ι : Type*} (s : Finset ι) (p q w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, p i ≤ q i) :
    0 ≤ ∑ i ∈ s, w i * (q i - p i) :=
  sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr (h i hi)))

theorem curvature (p : ℝ) : p*(1-p) ≤ 1/4 := by
  nlinarith [sq_nonneg (p-1/2)]

theorem deficit (l t z C : ℝ) (h : -l ≤ -t*z + C*t^2/8)
    (hc : t*C ≤ 4*z) (ht : 0 ≤ t) : t*z/2 ≤ l := by
  have := mul_le_mul_of_nonneg_left hc ht
  nlinarith

theorem hall (a b : ℝ) (h : 0 < a+b) :
    a/(a+b) ≤ 3/4 ↔ a ≤ 3*b := by
  rw [div_le_div_iff₀ h (by norm_num : (0:ℝ) < 4)]
  constructor <;> intro h <;> linarith

theorem relative (p m : ℝ) (h : 0 < p+m) :
    p/(p+m) - 3/4 = (p-3*m)/(4*(p+m)) := by
  have hn := h.ne'
  field_simp
  ring

end BOC.AxisHall

#print axioms BOC.AxisHall.pivot
#print axioms BOC.AxisHall.count
#print axioms BOC.AxisHall.mixture
#print axioms BOC.AxisHall.cut
#print axioms BOC.AxisHall.curvature
#print axioms BOC.AxisHall.deficit
#print axioms BOC.AxisHall.hall
#print axioms BOC.AxisHall.relative
