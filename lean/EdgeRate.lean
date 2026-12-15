import FirstMiss

namespace BOC.EdgeRate
open Finset

open BOC.FirstMiss

theorem prodLower {a : ℝ} (ha : 0 ≤ a) (s : List ℝ)
    (hs : ∀ x ∈ s, a ≤ x) : a^s.length ≤ s.prod := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact mul_le_mul (hs x (by simp)) (ih (fun y hy => hs y (by simp [hy])))
      (pow_nonneg ha _) (ha.trans (hs x (by simp)))

theorem obstruction {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (s : List ℝ)
    (hs : ∀ x ∈ s, a ≤ x) (hne : s ≠ []) (h : s.length ≤ n) :
    a^n ≤ loss s n := by
  induction n with
  | zero => cases s <;> simp_all
  | succ n ih =>
    by_cases ht : s.length = n+1
    · rw [← ht, leading]; exact prodLower ha s hs
    cases s with
    | nil => contradiction
    | cons x s =>
      have hx := hs x (by simp)
      have ht' : ∀ y ∈ s, 0 ≤ y := fun y hy => ha.trans (hs y (by simp [hy]))
      rw [pow_succ', loss]
      exact mul_le_mul hx ((ih (by omega)).trans (le_add_of_nonneg_right (positive n s ht')))
        (pow_nonneg ha _) (ha.trans hx)

theorem layer {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (s : List ℝ)
    (hs : ∀ x ∈ s, a ≤ x) (hne : s ≠ []) (h : s.length ≤ n)
    (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (d : ℕ) (hd : n < d) :
    c n*a^n ≤ ∑ i ∈ range d, c i*loss s i := by
  have hh : ∀ y ∈ s, 0 ≤ y := fun y hy => ha.trans (hs y hy)
  exact (mul_le_mul_of_nonneg_left (obstruction ha n s hs hne h) (hc n)).trans
    (single_le_sum (f := fun i => c i * loss s i) (fun i _ => mul_nonneg (hc i) (positive i s hh))
      (mem_range.mpr hd))

theorem subrange {c d : ℝ} (hd : 2 < d*c) :
    1 < d*(c/2) := by nlinarith

theorem exponents {c : ℝ} (hc : c < 1/3) :
    0 < 1-c-2*c := by linarith

theorem average {ι : Type*} {s : Finset ι} (w f : ι → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    (good : ι → Prop) [DecidablePred good] (a b : ℝ)
    (hu : b+a < ∑ x ∈ s, w x * f x)
    (he : (∑ x ∈ s.filter (fun x => ¬good x), w x*f x) ≤ b)
    (ha : 0 ≤ a) : ∃ x ∈ s, good x ∧ a < f x := by
  by_contra! hh
  have h₁ : (∑ x ∈ s.filter good, w x*f x) ≤ a := by
    calc
      _ ≤ ∑ x ∈ s.filter good, w x * a := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
        exact mul_le_mul_of_nonneg_left (hh x h₁ h₂) (hw x h₁)
      _ ≤ ∑ x ∈ s, w x * a :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => mul_nonneg (hw x hx) ha
      _ = a := by rw [← sum_mul, hs, one_mul]
  rw [← sum_filter_add_sum_filter_not s good] at hu
  linarith

theorem transfer {x y d e : ℝ} (hx : |x| ≤ d) (hy : |y| ≤ e) :
    |x-y| ≤ d+e := (abs_sub x y).trans (add_le_add hx hy)

end BOC.EdgeRate
#print axioms BOC.EdgeRate.prodLower
#print axioms BOC.EdgeRate.obstruction
#print axioms BOC.EdgeRate.layer
#print axioms BOC.EdgeRate.subrange
#print axioms BOC.EdgeRate.exponents
#print axioms BOC.EdgeRate.average
#print axioms BOC.EdgeRate.transfer
