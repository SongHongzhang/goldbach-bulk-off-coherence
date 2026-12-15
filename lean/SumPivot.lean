import Mathlib

namespace BOC.SumPivot
open Finset

theorem ordered {i j w : ℤ} (h : i < j) : w-j < w-i := by omega

theorem first {F : Type*} [Field F] {i w : ℤ} (x c : ℤ → F)
    (hi : x i ≠ 0) (hx : ∀ j, j < i → x j = 0) (hc : c (w-i) ≠ 0) :
    c (w-i)*x (w-(w-i)) ≠ 0 ∧ ∀ j, w-i < j → c j*x (w-j) = 0 := by
  constructor
  · rw [show w-(w-i)=i by omega]
    exact mul_ne_zero hc hi
  · intro j hj
    rw [hx _ (by omega), mul_zero]

theorem independent {F ι : Type*} [Field F] [LinearOrder ι] [Fintype ι]
    (v : ι → ι → F) (diag : ∀ i, v i i ≠ 0)
    (zeros : ∀ i j, i < j → v j i = 0) : LinearIndependent F v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  let s := univ.filter fun i => g i ≠ 0
  have hn : s.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let i := s.min' hn
  have hi : g i ≠ 0 := (mem_filter.mp (min'_mem s hn)).2
  have he := congrArg (LinearMap.proj (R := F) (φ := fun _ : ι => F) i) hg
  rw [map_sum, map_zero, sum_eq_single i] at he
  · exact (mul_ne_zero hi (diag i)) he
  · intro k _ hk
    by_cases h : g k = 0
    · rw [h, zero_smul, map_zero]
    have h' : i ≤ k := min'_le s _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [zeros i k (lt_of_le_of_ne h' (Ne.symm hk))]
  · simp

theorem expand {a b u v d e : ℕ} (hd : 0 < d) (h : a*d=b*e)
    (hc : u*e ≤ v*d) : a*u ≤ b*v := by
  apply le_of_mul_le_mul_right _ hd
  calc
    a*u*d = (a*d)*u := by ring
    _ = b*(u*e) := by rw [h]; ring
    _ ≤ b*(v*d) := Nat.mul_le_mul_left _ hc
    _ = b*v*d := by ring

theorem count {a b r v K d : ℕ} (h : a*r ≤ b*v)
    (hd : d+b+1=a*K) : b*r+d*r+r ≤ b*K*v := by
  calc
    b*r+d*r+r = (d+b+1)*r := by ring
    _ = K*(a*r) := by rw [hd]; ring
    _ ≤ K*(b*v) := Nat.mul_le_mul_left _ h
    _ = b*K*v := by ring

theorem geometric (b : ℕ) : (∑ r ∈ range b, (1/2:ℝ)^(r+1)) < 1 := by
  have h : (∑ r ∈ range b, (1/2:ℝ)^(r+1)) = 1-(1/2:ℝ)^b := by
    induction b with
    | zero => simp
    | succ b ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  exact sub_lt_self _ (by positivity)

theorem contract {b d K : ℝ} (hb : 0 < b) (hd : 0 < d) (hk : 0 < K) (t : ℝ) :
    Real.log (b*d) - t*Real.log (b*K) - (1-t)*Real.log d =
    t*Real.log (d/K) + (1-t)*Real.log b := by
  rw [Real.log_mul hb.ne' hd.ne', Real.log_mul hb.ne' hk.ne', Real.log_div hd.ne' hk.ne']
  ring

end BOC.SumPivot
#print axioms BOC.SumPivot.ordered
#print axioms BOC.SumPivot.first
#print axioms BOC.SumPivot.independent
#print axioms BOC.SumPivot.expand
#print axioms BOC.SumPivot.count
#print axioms BOC.SumPivot.geometric
#print axioms BOC.SumPivot.contract
