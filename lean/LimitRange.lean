import Mathlib

noncomputable section
namespace BOC.LimitRange

open Finset

theorem cut {ι : Type*} [DecidableEq ι] (A I : Finset ι) (x y : ι → ℝ) (w : ℝ)
    (hi : ∀ p ∈ I, w * y p ≤ x p)
    (ho : ∀ p ∈ A, p ∉ I → x p ≤ w * y p) :
    (∑ p ∈ A, x p) - w * ∑ p ∈ A, y p ≤
      (∑ p ∈ I, x p) - w * ∑ p ∈ I, y p := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  let f := fun p => x p - w * y p
  have h1 : (∑ p ∈ A ∪ I, f p) ≤ ∑ p ∈ I, f p := by
    rw [← sum_sdiff (subset_union_right (s₁ := A) (s₂ := I))]
    refine add_le_of_nonpos_left (sum_nonpos fun p hp => ?_)
    obtain ⟨hu, hn⟩ := mem_sdiff.mp hp
    exact sub_nonpos.mpr (ho p ((mem_union.mp hu).resolve_right hn) hn)
  exact le_trans (sum_le_sum_of_subset_of_nonneg subset_union_left (fun p hp hn =>
    sub_nonneg.mpr (hi p ((mem_union.mp hp).resolve_left hn)))) h1

theorem threshold {r s b : ℝ} (hs : s ≤ Real.log (2 - b - Real.exp (-r)))
    (hp : 0 < 2 - b - Real.exp (-r)) :
    0 < 2 - b - Real.exp s ∧ -Real.log (2 - b - Real.exp s) ≤ r := by
  have h : Real.exp (-r) ≤ 2 - b - Real.exp s := by
    linarith [(Real.le_log_iff_exp_le hp).mp hs]
  have hpos := lt_of_lt_of_le (Real.exp_pos _) h
  exact ⟨hpos, by linarith [(Real.le_log_iff_exp_le hpos).mpr h]⟩

theorem bounds {a r t m s z : ℝ} (ha : 1 ≤ a) (ht : t ≤ m)
    (hl : r-m ≤ z) (hu : z ≤ a*(r-m)) :
    r-s ≤ m+z-s ∧ m+z-s ≤ a*r-(a-1)*t-s := by
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht)]

theorem fill {a r s t d : ℝ} (ha : 1 < a) (hl : r-s ≤ d)
    (hu : d ≤ a*r-(a-1)*t-s) :
    ∃ u ∈ Set.Icc t r, u + a*(r-u)-s = d := by
  have h : 0 < a-1 := by linarith
  refine ⟨(a*r-s-d)/(a-1), ⟨(le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_⟩, ?_⟩
  · linarith
  · linarith
  · field_simp
    ring

theorem segment {d s : ℝ} (hs : 0 < s) (h : Real.exp s - 1 ≤ d) :
    let z := d / (Real.exp s-1)
    1 ≤ z ∧ Real.log ((z+d)/z) = s := by
  have hp : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  have hd := hp.trans_le h
  dsimp only
  constructor
  · exact (one_le_div hp).mpr h
  · have e : (d/(Real.exp s-1)+d)/(d/(Real.exp s-1)) = Real.exp s := by
      field_simp
      ring
    rw [e, Real.log_exp]

end BOC.LimitRange
#print axioms BOC.LimitRange.cut
#print axioms BOC.LimitRange.threshold
#print axioms BOC.LimitRange.bounds
#print axioms BOC.LimitRange.fill
#print axioms BOC.LimitRange.segment
