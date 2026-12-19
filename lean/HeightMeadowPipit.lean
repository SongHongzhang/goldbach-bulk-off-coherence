import Mathlib

namespace BOC.HeightMeadowPipit

theorem select (p c s m : ℤ) (hp : p=0 ∨ p=1) :
    (if p=1 then s else m+c) = c-p*(c-s)+(1-p)*m := by
  rcases hp with rfl|rfl <;> simp
  ring

theorem separate (m c s : ℤ) (hc : 0 ≤ c) (hs : s < m) :
    min s (m+c)=s := min_eq_left (by omega)

theorem transposeCost (p c s m : ℝ) :
    (1-p)*(m+c)+p*s-(1-p)*m-c = -p*(c-s) := by ring

theorem hinge (a b : ℝ) : max a b-a=max 0 (b-a) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  · rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]

theorem convexLower {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    max 0 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, max 0 (f i) := by
  exact max_le (Finset.sum_nonneg (fun _ _ => le_max_left _ _))
    (Finset.sum_le_sum (fun _ _ => le_max_right _ _))

theorem rowLoss (u v b r : ℝ) (hv : v ≤ 1) (hr : -1 ≤ r) :
    max 0 (v-b-u-r) ≤ max 0 (2-b-u) := by
  exact max_le_max le_rfl (by linarith)

theorem coprimeStep (y k : ℕ) (hy : Nat.Coprime y 2) :
    Nat.Coprime y (y+2^k) := by
  rw [Nat.coprime_self_add_right]; exact hy.pow_right k

theorem oneSided (j f c d m : ℝ) (he : c-d+m ≤ f)
    (h : j ≤ -d) : j ≤ f-c-m := by linarith

#print axioms select
#print axioms separate
#print axioms transposeCost
#print axioms hinge
#print axioms convexLower
#print axioms rowLoss
#print axioms coprimeStep
#print axioms oneSided

end BOC.HeightMeadowPipit
