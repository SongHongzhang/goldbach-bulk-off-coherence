import Mathlib

namespace BOC.AxisFace

open Finset

theorem sharp {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, f i ≤ g i) (he : ∑ i ∈ s, f i = ∑ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  intro i hi
  by_contra hne
  have hlt := sum_lt_sum h ⟨i,hi,lt_of_le_of_ne (h i hi) hne⟩
  exact (ne_of_lt hlt) he

theorem light (p m : ℝ) (hp : m < p) (hm : 0 < m) (r d : ℕ)
    (hr : r ≤ d) (h : p^r*m^(d-r) = m^d) : r = 0 := by
  by_contra hn
  have ha := pow_lt_pow_left₀ hp hm.le hn
  have hb := mul_lt_mul_of_pos_right ha (pow_pos hm (d-r))
  rw [← pow_add, Nat.add_sub_of_le hr, h] at hb
  exact (lt_irrefl _ hb)

theorem lead (a : ℤ) (h : a ≠ 0) : (1 : ℤ) ≤ a^2 := by
  rcases lt_or_gt_of_ne h with ht|ht
  · nlinarith [show a ≤ -1 by omega]
  · nlinarith [show 1 ≤ a by omega]

theorem single {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (h : ∑ i ∈ s, a i ^ 2 = 1) :
    ∃ j ∈ s, (a j = 1 ∨ a j = -1) ∧ ∀ i ∈ s, i ≠ j → a i = 0 := by
  classical
  have hn : ∃ j ∈ s, a j ≠ 0 := by
    by_contra! g
    simp [sum_eq_zero (s := s) (f := fun i => a i ^ 2)
      (fun i hi => by simp [g i hi])] at h
  obtain ⟨j,hj,hj'⟩ := hn
  rw [← add_sum_erase s _ hj] at h
  have hs : 0 ≤ ∑ i ∈ s.erase j, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ha := lead _ hj'
  refine ⟨j,hj,?_,?_⟩
  · rcases lt_or_gt_of_ne hj' with g|g
    · right
      nlinarith [show a j ≤ -1 by omega]
    · left
      nlinarith [show 1 ≤ a j by omega]
  · intro i hi hij
    have he := single_le_sum (f := fun i => a i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hij,hi⟩)
    by_contra g
    linarith [lead _ g]

theorem pivot (D M : ℝ) (h : 0 < D) (hM : 0 < M)
    (t j : ℕ) (hl : t ≤ j)
    (he : (4*M/D)^t = (min 1 (4*M/D))^j) :
    (D < 4*M → t = 0) ∧ (4*M < D → t = j) := by
  have ha : 0 < 4*M/D := by positivity
  constructor
  · intro g
    have h1 : 1 < 4*M/D := (one_lt_div h).mpr g
    rw [min_eq_left h1.le,one_pow] at he
    by_contra hn
    exact (ne_of_gt (one_lt_pow₀ h1 hn)) he
  · intro g
    have h1 : 4*M/D < 1 := (div_lt_one h).mpr g
    rw [min_eq_right h1.le] at he
    by_contra hn
    exact (ne_of_gt (pow_right_strictAnti₀ ha h1 (lt_of_le_of_ne hl hn))) he

theorem change (p m : ℝ) :
    (p+m)+4*m - 2*(p+m) = 3*m-p := by ring

end BOC.AxisFace
#print axioms BOC.AxisFace.sharp
#print axioms BOC.AxisFace.light
#print axioms BOC.AxisFace.lead
#print axioms BOC.AxisFace.single
#print axioms BOC.AxisFace.pivot
#print axioms BOC.AxisFace.change
