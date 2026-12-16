import Mathlib

namespace BOC.HeightShrike

open Finset

variable {R : Type*} [CommRing R] [IsDomain R]

theorem rootSum {w : R} {n : ℕ} (h : w^n=1) (hw : w ≠ 1) :
    ∑ i ∈ range n, w^i = 0 := by
  have e := geom_sum_mul w n
  rw [h, sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hw)

theorem dividesLength (w : R) (n b : ℕ) (h : (w^b)^n=1) (hw : w^b ≠ 1) :
    w-1 ∣ (n : R) := by
  have d : w-1 ∣ ∑ i ∈ range n, ((w^b)^i-1) := by
    apply dvd_sum
    intro i _
    rw [← pow_mul]
    exact ⟨_, (mul_geom_sum w (b*i)).symm⟩
  rw [sum_sub_distrib, rootSum h hw, zero_sub, sum_const, card_range, nsmul_one] at d
  exact dvd_neg.mp d

theorem diffUnit (w : R) (a b : ℕ) (h : w^(a*b)=1)
    (ha : w^a ≠ 1) (hb : w^b ≠ 1) (hc : b = 2*a+1) : IsUnit (w-1) := by
  have da := dividesLength w a b (by rw [← pow_mul, Nat.mul_comm, h]) hb
  have db := dividesLength w b a (by rw [← pow_mul, h]) ha
  have e := dvd_sub db (dvd_mul_of_dvd_right da (2:R))
  rw [hc] at e
  push_cast at e
  rw [add_sub_cancel_left] at e
  exact isUnit_of_dvd_one e

theorem plusUnit (w : R) (n : ℕ) (h : w^(2*n+1)=1) (hw : w ≠ 1) :
    IsUnit (1+w) := by
  have hs := rootSum h hw
  have he : ∑ i ∈ range (2*n), w^i =
      (1+w)*∑ i ∈ range n, (w^2)^i := by
    clear hs h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,
        pow_succ, pow_mul]
      ring
  rw [sum_range_succ, he] at hs
  apply isUnit_of_dvd_one
  refine ⟨-w * (∑ i ∈ range n, (w^2)^i), ?_⟩
  rw [pow_succ] at h
  linear_combination h.symm + w * hs

omit [IsDomain R] in
theorem shift (x y z : R) (c : R) (h : (x+y)*z=c) :
    x*z+z*y=c := by rw [← h]; ring

omit [IsDomain R] in
theorem diagonal (x : R) (k : ℕ) : (x+x)*2^k = 2^(k+1)*x := by ring

theorem countSum {ι : Type*} [Fintype ι] (a b : ι → ℕ) (h : ∀ i, b i ≤ a i) :
    (∑ i, (a i-b i)) + ∑ i, b i = ∑ i, a i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h i)

#print axioms rootSum
#print axioms dividesLength
#print axioms diffUnit
#print axioms plusUnit
#print axioms shift
#print axioms diagonal
#print axioms countSum

end BOC.HeightShrike
