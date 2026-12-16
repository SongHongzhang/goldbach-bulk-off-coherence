import Mathlib

namespace BOC.HeightLocal

open Finset

theorem power {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    ∏ i ∈ s, (1+(u i)^2) = ∑ t ∈ s.powerset, (∏ i ∈ t, u i)^2 := by
  rw [prod_one_add]
  simp_rw [prod_pow]

theorem tail {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    ∏ i ∈ s, (1+(u i)^2) - 1 - ∑ i ∈ s, (u i)^2 =
      ∑ t ∈ s.powerset.filter (fun a => 1 < a.card), (∏ i ∈ t, u i)^2 := by
  classical
  rw [power]
  have he : s.powerset.filter (fun a => ¬ 1 < a.card) =
      insert ∅ (s.image fun i => ({i} : Finset ι)) := by
    ext t
    rw [mem_filter, mem_powerset, mem_insert, mem_image]
    constructor
    · rintro ⟨ht, hc⟩
      rcases t.eq_empty_or_nonempty with h|h
      · exact Or.inl h
      · obtain ⟨x, rfl⟩ := card_eq_one.mp
          (show t.card = 1 by have := card_pos.mpr h; omega)
        exact Or.inr ⟨x, ht (mem_singleton_self x), rfl⟩
    · rintro (rfl|⟨x,hx,rfl⟩) <;> simp_all
  have h := sum_filter_add_sum_filter_not s.powerset (fun a => 1 < a.card)
    (fun t => (∏ i ∈ t, u i)^2)
  rw [he, sum_insert (by simp), sum_image (by
    intro i _ j _ e
    simpa using e)] at h
  simp only [prod_empty, one_pow, prod_singleton] at h
  linarith

theorem fair (a b u : ℝ) :
    (1+u)/2*a + (1-u)/2*b = (a+b)/2 + u*((a-b)/2) := by ring

theorem score (a b c u : ℝ) :
    ((1+u)*a+(1-u)*b)/2-c =
      ((a+b)/2-c)+u*(a-b)/2 := by ring

theorem commute {R : Type*} [Ring R] (x y : R) (h : x*y=y*x) (m : ℕ) :
    (x+y)^m*(x-y)=(x-y)*(x+y)^m := by
  have hc : Commute (x+y) (x-y) := by
    show (x+y)*(x-y)=(x-y)*(x+y)
    rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add, h]
    abel
  exact hc.pow_left m

theorem ordered {R : Type*} [Ring R] (A B X Y : R) :
    A*X*Y*B-A*Y*X*B=A*(X*Y-Y*X)*B := by
  rw [mul_sub, sub_mul, ← mul_assoc A X, ← mul_assoc A Y]

theorem localTerm (p t a b c n : ℝ) (hc : c ≠ 0)
    (h : b ≠ 0) :
    (b*c)*(n/c*(p-t)+(b*n*t-a)/(b*c)) = b*n*p-a := by
  field_simp
  ring

#print axioms power
#print axioms tail
#print axioms fair
#print axioms score
#print axioms commute
#print axioms ordered
#print axioms localTerm
end BOC.HeightLocal
