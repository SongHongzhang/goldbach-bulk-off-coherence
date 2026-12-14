import Mathlib

namespace BOC.ShortRelation

theorem collision {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (h : ∑ i ∈ I, a i = 1) :
    (1 : ℝ) ≤ I.card * ∑ i ∈ I, (a i)^2 := by
  have ht := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) a
  simpa [h] using ht

theorem witness {ι : Type*} [DecidableEq ι] (I : Finset ι) (o : ι) (ho : o ∈ I)
    (a K c : ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hs : ∑ i ∈ I, a i = 1)
    (hk : ∀ i ∈ I, 0 ≤ K i) (hc : ∀ i ∈ I, -1 ≤ c i)
    (ko : K o = 1) (co : c o = 1)
    (small : ∑ i ∈ I, a i * K i * c i < a o - t) :
    ∃ i ∈ I, t < K i ∧ c i < 0 := by
  by_contra! h
  have lb : ∀ i ∈ I, (if i = o then a o else 0) - a i * t ≤ a i * K i * c i := by
    intro i hi
    have ai := ha i hi
    have ki := hk i hi
    split
    · rename_i eq
      subst i
      rw [ko, co, mul_one, mul_one]
      exact sub_le_self _ (mul_nonneg ai ht)
    · rcases le_or_gt (K i) t with hl|hl
      · nlinarith [mul_le_mul_of_nonneg_left (hc i hi) (mul_nonneg ai ki),
          mul_le_mul_of_nonneg_left hl ai]
      · exact (sub_nonpos.mpr (mul_nonneg ai ht)).trans
          (mul_nonneg (mul_nonneg ai ki) (h i hi hl))
  have hh := Finset.sum_le_sum lb
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul, Finset.sum_ite_eq', ite_eq_left ho] at hh
  exact small.not_ge hh

end BOC.ShortRelation
#print axioms BOC.ShortRelation.collision
#print axioms BOC.ShortRelation.witness
