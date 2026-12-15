import Mathlib

namespace BOC.OddWindow
open Finset

theorem oddProjection {ι : Type*} (s : Finset ι) (f : ι → ℝ) (z : ι → ι)
    (hz : ∀ i ∈ s, z i ∈ s) (hi : ∀ i ∈ s, z (z i) = i) :
    (∑ i ∈ s, (f i - f (z i))^2) / 2 =
      (∑ i ∈ s, (f i)^2) - ∑ i ∈ s, f i * f (z i) := by
  have h : (∑ i ∈ s, f (z i)^2) = ∑ i ∈ s, f i^2 := by
    refine sum_bij (fun i _ => z i) hz ?_ ?_ (fun _ _ => rfl)
    · intro i ii j jj hh
      simpa [hi i ii, hi j jj] using congrArg z hh
    · exact fun i ii => ⟨z i, hz i ii, hi i ii⟩
  have g : (∑ i ∈ s, (f i - f (z i))^2) =
      ∑ i ∈ s, ((f i)^2 + (f (z i))^2 - 2*(f i*f (z i))) :=
    sum_congr rfl fun _ _ => by ring
  rw [g, sum_sub_distrib, sum_add_distrib, h, ← mul_sum]
  ring

theorem cancel {ι : Type*} (s : Finset ι) (w r e : ι → ℝ) (D : ℝ)
    (hw : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * (D - r i + e i)) =
      D - (∑ i ∈ s, w i * r i) + ∑ i ∈ s, w i * e i := by
  simp_rw [mul_add, mul_sub]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hw, one_mul]

theorem cutoff {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    1-a*b ≤ (1-a)+(1-b) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem budget {J E t u d e : ℝ} (h : |J-E| ≤ e+d)
    (h₁ : t+u+d ≤ E) (h₂ : e ≤ u) : t ≤ J := by
  linarith [(abs_le.mp h).1]

theorem split {a x y d e : ℝ} (ha : 0 ≤ a)
    (h : a*x ≤ e ∨ a*x ≤ d) (he : 0 ≤ e) (hd : 0 ≤ d) (hy : y ≤ x) :
    a*y ≤ e+d := by
  have h' := mul_le_mul_of_nonneg_left hy ha
  rcases h with h | h <;> linarith

theorem squareTail {a b ε : ℝ} (h : |a-b| ≤ ε) :
    |a^2-b^2| ≤ ε*(|a|+|b|) := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul (abs_add_le a b) h (abs_nonneg _) (by positivity) |>.trans
    (le_of_eq (mul_comm _ _))

theorem lift {x v : ℤ} (hx : Odd x) :
    (v-1)*x ≡ v-x [ZMOD 2*v] := by
  obtain ⟨a, rfl⟩ := hx
  rw [Int.modEq_iff_dvd]
  exact ⟨-a, by ring⟩

theorem involution {v : ℤ} (hv : Even v) :
    (v-1)^2 ≡ 1 [ZMOD 2*v] := by
  obtain ⟨a, rfl⟩ := hv
  rw [Int.modEq_iff_dvd]
  exact ⟨1-a, by ring⟩

theorem near {x y v : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hx' : 3*x ≤ 4*v) (hy' : 3*y ≤ 4*v)
    (h : x+y ≡ v [ZMOD 2*v]) : x+y = v := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨a, ha⟩ := h
  have hv : 0 < v := by omega
  rcases lt_trichotomy a 0 with hm|hm|hm
  · have : a ≤ -1 := by omega
    nlinarith
  · subst a
    linarith
  · have : 1 ≤ a := by omega
    nlinarith

theorem sector {z : ℂ} (hz : z^2 = 1) :
    1-z = if z = -1 then 2 else 0 := by
  have h : (z-1)*(z+1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp h with h|h
  · rw [sub_eq_zero.mp h]
    norm_num
  · rw [show z = -1 by linear_combination h]
    norm_num

end BOC.OddWindow
#print axioms BOC.OddWindow.oddProjection
#print axioms BOC.OddWindow.cancel
#print axioms BOC.OddWindow.cutoff
#print axioms BOC.OddWindow.budget
#print axioms BOC.OddWindow.split
#print axioms BOC.OddWindow.squareTail
#print axioms BOC.OddWindow.lift
#print axioms BOC.OddWindow.involution
#print axioms BOC.OddWindow.near
#print axioms BOC.OddWindow.sector
