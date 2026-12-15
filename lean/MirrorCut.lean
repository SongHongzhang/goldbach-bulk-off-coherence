import Mathlib

namespace BOC.MirrorCut
open Finset

theorem mainCancel (p c u b : ℝ) :
    2*p - c - (2*u-b*u) = 2*(p-u) - (c-b*u) := by ring

theorem joint (d q g : ℝ) (hd : 0 < d) (hq : 0 < q) (hg : 1 ≤ g) :
    |g/(d*q) - 1/d*(1/q)| ≤ g/(d*q) := by
  rw [one_div, one_div, ← mul_inv, ← one_div, ← sub_div,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hg) (mul_pos hd hq).le)]
  exact div_le_div_of_nonneg_right (by linarith) (mul_pos hd hq).le

theorem capture {ι : Type*} (s : Finset ι) (f p : ι → ℝ)
    (h : ∑ i ∈ s, (f i - p i)*p i = 0) :
    ∑ i ∈ s, f i*p i = ∑ i ∈ s, (p i)^2 := by
  simp only [sub_mul, sum_sub_distrib, sub_eq_zero] at h
  simpa only [sq] using h

theorem feedback {ι : Type*} (s : Finset ι) (f p y : ι → ℝ)
    (h : ∑ i ∈ s, (f i - p i)*y i = 0)
    (B : ℝ) (hB : |∑ i ∈ s, f i*y i| ≤ B) :
    ∑ i ∈ s, (p i)^2 ≤ B + ∑ i ∈ s, p i*(p i-y i) := by
  simp only [sub_mul, sum_sub_distrib, sub_eq_zero] at h
  simp only [mul_sub, sum_sub_distrib, sq]
  linarith [(abs_le.mp hB).2]

theorem remove {ι : Type*} (s : Finset ι) (f p g q : ι → ℝ)
    (B : ℝ) (a : |∑ i ∈ s, p i*g i| ≤ B)
    (b : |∑ i ∈ s, f i*q i| ≤ B) (c : |∑ i ∈ s, p i*q i| ≤ B) :
    |(∑ i ∈ s, (f i-p i)*(g i-q i)) - ∑ i ∈ s, f i*g i| ≤ 3*B := by
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  rw [abs_le]
  rw [abs_le] at a b c
  constructor <;> linarith

theorem reflectEnergy (a b h t : ℝ) (e : a = b+h) (k : |h| ≤ t) :
    |a-b| ≤ t := by
  rwa [e, add_sub_cancel_left]

end BOC.MirrorCut
#print axioms BOC.MirrorCut.mainCancel
#print axioms BOC.MirrorCut.joint
#print axioms BOC.MirrorCut.capture
#print axioms BOC.MirrorCut.feedback
#print axioms BOC.MirrorCut.remove
#print axioms BOC.MirrorCut.reflectEnergy
