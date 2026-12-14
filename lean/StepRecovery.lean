import Mathlib

open Finset
namespace BOC.StepRecovery

theorem unique {p q : ℕ} {i j : ℤ} (hp : p.Prime) (hq : q.Prime)
    (hj : j ≠ 0) (hs : j.natAbs < p)
    (h : i * p = j * q) : p = q ∧ i = j := by
  have hn := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hn
  have hd : p ∣ j.natAbs * q := hn ▸ dvd_mul_left p i.natAbs
  have hq' : p ∣ q := (hp.dvd_mul.mp hd).resolve_left (by
    intro h'
    have ht : 0 < j.natAbs := Int.natAbs_pos.mpr hj
    exact hs.not_ge (Nat.le_of_dvd ht h'))
  have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp hq'
  subst q
  exact ⟨rfl, mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) h⟩

theorem row {ι : Type*} (s : Finset ι) (a w : ι → ℝ)
    (hw : ∀ i ∈ s, |w i| ≤ 1) :
    (∑ i ∈ s, w i * a i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i)^2 := by
  refine (sum_mul_sq_le_sq_mul_sq s w a).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have h : ∑ i ∈ s, (w i)^2 ≤ ∑ _i ∈ s, (1:ℝ) := by
    refine sum_le_sum fun i hi => ?_
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hw i hi) 2
  simpa using h

theorem recover (P : Finset ℕ) (T I : Finset ℤ) (m : ℤ) (a : ℤ → ℝ)
    (w : ℕ → ℤ → ℝ) (hp : ∀ p ∈ P, p.Prime)
    (ht : ∀ t ∈ T, t ≠ 0) (hs : ∀ p ∈ P, ∀ t ∈ T, t.natAbs < p)
    (hw : ∀ p ∈ P, ∀ t ∈ T, |w p t| ≤ 1)
    (hi : ∀ p ∈ P, ∀ t ∈ T, m + t*p ∈ I) :
    ∑ p ∈ P, (∑ t ∈ T, w p t * a (m+t*p))^2 ≤
      (T.card : ℝ) * ∑ v ∈ I, (a v)^2 := by
  let g : ℕ × ℤ → ℤ := fun u => m + u.2*u.1
  have hinj : Set.InjOn g (↑(P ×ˢ T) : Set (ℕ × ℤ)) := by
    rintro ⟨p,i⟩ hu ⟨q,j⟩ hv he
    obtain ⟨hp',_⟩ := mem_product.mp hu
    obtain ⟨hq',hj⟩ := mem_product.mp hv
    obtain ⟨rfl,rfl⟩ := unique (hp p hp') (hp q hq') (ht j hj) (hs p hp' j hj)
      (add_left_cancel (show m + i*p = m + j*q from he))
    rfl
  have hsub : (P ×ˢ T).image g ⊆ I := by
    intro v hv
    obtain ⟨⟨p,t⟩,hu,rfl⟩ := mem_image.mp hv
    exact hi p (mem_product.mp hu).1 t (mem_product.mp hu).2
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun v => (a v)^2) hsub
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image hinj, sum_product] at hsum
  refine le_trans (sum_le_sum fun p hp' => row T (fun t => a (m+t*p)) (w p) (hw p hp')) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

theorem exponents :
    1/20 + 3/8 - 9/20 = (-1/40:ℝ) ∧
    2*(1/20) - (9/20)/2 ≤ (-1/40:ℝ) := by norm_num

end BOC.StepRecovery

#print axioms BOC.StepRecovery.unique
#print axioms BOC.StepRecovery.row
#print axioms BOC.StepRecovery.recover
#print axioms BOC.StepRecovery.exponents
