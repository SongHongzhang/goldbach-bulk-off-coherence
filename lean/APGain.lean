import Mathlib

namespace BOC.APGain

open Finset

theorem excess {s u z b : ℝ} (hb : 0 ≤ b) (hs : s ≤ b) (hu : s ≤ u*Real.exp z)
    (hz : 0 ≤ z) : s ≤ u+b*z := by
  have h : s * Real.exp (-z) ≤ u := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos z)]
    exact hu
  have hi := Real.add_one_le_exp (-z)
  by_cases hpos : 0 ≤ s
  · nlinarith [mul_le_mul_of_nonneg_left hi hpos, mul_le_mul_of_nonneg_right hs hz]
  have hn : s * Real.exp (-z) ≥ s := by
    have : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  nlinarith

theorem recover {ι : Type*} (s : Finset ι) (w j d z : ι → ℝ)
    (a u b e : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hw : ∀ i ∈ s, w i ∈ Set.Icc (0:ℝ) 1)
    (hd : ∀ i ∈ s, 0 ≤ d i)
    (hz : ∀ i ∈ s, 0 ≤ z i)
    (hj : ∀ i ∈ s, j i ≤ d i + 3*(u + b*z i) + a)
    (hm : ∑ i ∈ s, w i * d i + e ≤ ∑ i ∈ s, w i * j i) :
    e ≤ ((s.filter (fun i => 0 ≤ j i)).card : ℝ)*(3*u+a) +
      3*b*∑ i ∈ s, z i := by
  have hpoint : ∀ i ∈ s, w i*j i ≤ w i*d i +
      ((if 0 ≤ j i then 3*u+a else 0) + 3*b*z i) := by
    intro i hi
    obtain ⟨hw0,hw1⟩ := hw i hi
    have ht := mul_nonneg hb (hz i hi)
    split
    next hg => nlinarith [mul_le_mul_of_nonneg_left (hj i hi) hw0,
      mul_le_mul_of_nonneg_right hw1 (by nlinarith : 0 ≤ 3*(u + b*z i) + a)]
    next hg => nlinarith [mul_nonneg hw0 (hd i hi)]
  have h := hm.trans (sum_le_sum hpoint)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum] at h
  exact le_of_add_le_add_left h

theorem transfer {d e w u p q a k c : ℝ}
    (hu : 0 ≤ u) (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 ≤ p)
    (hq : p ≤ q) (hb : w ≤ a*u)
    (h1 : d ≤ w*p+k) (h2 : c*u*q-k ≤ e) :
    c*(d-k) ≤ a*(e+k) := by
  calc
    _ ≤ c*(w*p) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ ≤ c*(a*u*q) := mul_le_mul_of_nonneg_left (mul_le_mul hb hq hp
      (mul_nonneg ha hu)) hc.le
    _ = a*(c*u*q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) ha

theorem moveCut {x y v z : ℝ} (hy : 0 ≤ y)
    (hv : v ≤ y*z) (ht : x*y < v) : x < z := by
  by_contra! hz
  nlinarith

theorem second {t c e : ℝ} (ht : c < t) :
    t^2*(e/(t-c)-e/t) = e*c*t/(t-c) := by
  have hn : t-c ≠ 0 := by linarith
  by_cases h : t = 0
  · simp [h]
  field_simp
  ring

theorem density {e k h a : ℝ} (he : 0 < h) (ha : 0 < a) (hk : 0 < k) :
    e / (3*(2*a*h/k)) * h/k = e/(6*a) := by
  field_simp
  ring

end BOC.APGain
#print axioms BOC.APGain.excess
#print axioms BOC.APGain.recover
#print axioms BOC.APGain.transfer
#print axioms BOC.APGain.moveCut
#print axioms BOC.APGain.second
#print axioms BOC.APGain.density
