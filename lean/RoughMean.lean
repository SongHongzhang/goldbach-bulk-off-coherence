import Mathlib

noncomputable section
namespace BOC.RoughMean
open Finset

theorem erase {ι : Type*} (S : Finset ι) (a c : ι → ℝ)
    (u b e : ℝ) (hz : ∑ i ∈ S, c i = 0)
    (h : ∀ i ∈ S, |a i - (u + b*c i)| ≤ e) :
    |(∑ i ∈ S, a i) - S.card * u| ≤ S.card * e := by
  have hd : ∑ i ∈ S, (u + b*c i) = S.card * u := by
    rw [sum_add_distrib, ← mul_sum,hz]
    simp
  rw [← hd,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans (by simp))

theorem triangle {X x : ℝ} :
    min X (2*X-x) = (2*X-x) - max (X-x) 0 := by
  rcases le_total x X with ha | ha
  · rw [min_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    ring

theorem extra {ι : Type*} [DecidableEq ι] (S D : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, f i ≤ 1) :
    ∑ i ∈ S, w i*f i ≤ (∑ i ∈ D, w i*f i) + ∑ i ∈ S \ D, w i := by
  classical
  calc
    _ = (∑ i ∈ S ∩ D, w i*f i) + ∑ i ∈ S \ D, w i*f i :=
      (sum_inter_add_sum_sdiff S D _).symm
    _ ≤ _ := add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun i _ _ => mul_nonneg (hw i) (hf i)))
      (sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (hu i))

theorem expand {b : ℝ} : (1+b)^2-1 = 2*b+b^2 := by ring

theorem extract {ι : Type*} (S : Finset ι) (w d u : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hn : ∑ i ∈ S, w i = 1)
    {m M r e : ℝ} (hr : 0 < r) (hu : ∀ i ∈ S, u i ≤ M)
    (hd : ∀ i ∈ S, 0 ≤ d i)
    (h : m < ∑ i ∈ S, w i * u i - r*∑ i ∈ S, w i*d i)
    (he : M ≤ m+r*e) : ∃ i ∈ S, m < u i ∧ d i < e := by
  by_contra! hc
  apply h.not_ge
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, w i*m := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_left_comm r, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      rcases lt_or_ge m (u i) with hh | hh
      · linarith [hu i hi,mul_le_mul_of_nonneg_left (hc i hi hh) hr.le]
      · linarith [mul_nonneg hr.le (hd i hi)]
    _ = _ := by rw [← sum_mul,hn,one_mul]

theorem scale {k h t g c a L : ℝ} (hk : 0 < k) (hh : 0 < h)
    (ht : a < t) (hg : g = 2*h*(t-c)/k) :
    8*g*(L*k/(h*(t-a))) = 16*L*((t-c)/(t-a)) := by
  rw [hg]
  have ha : 0 < t-a := by linarith
  field_simp
  ring

end BOC.RoughMean
#print axioms BOC.RoughMean.erase
#print axioms BOC.RoughMean.triangle
#print axioms BOC.RoughMean.extra
#print axioms BOC.RoughMean.expand
#print axioms BOC.RoughMean.extract
#print axioms BOC.RoughMean.scale
