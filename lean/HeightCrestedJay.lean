import Mathlib

namespace BOC.HeightCrestedJay

noncomputable def diff (y t : ℤ) : ℝ :=
  Real.log (Int.gcd y t) - Real.log (Int.gcd y (1-t))

theorem flip (y t : ℤ) : diff y (1-t) = -diff y t := by
  simp [diff, sub_sub_cancel]

theorem meanZero {ι : Type*} [Fintype ι] (y : ℤ) (t : ι → ℤ) (e : Equiv.Perm ι)
    (he : ∀ i, diff y (t (e i)) = diff y (1-t i)) :
    ∑ i, diff y (t i) = 0 := by
  have h := Equiv.sum_comp e (fun i => diff y (t i))
  change ∑ i, diff y (t (e i)) = ∑ i, diff y (t i) at h
  simp_rw [he, flip, Finset.sum_neg_distrib] at h
  linarith

theorem hit (p t : ℤ) (h : p ∣ t) : diff p t = Real.log p.natAbs := by
  have e : Int.gcd p (1-t) = 1 := by
    have a := Int.gcd_dvd_left p (1-t)
    have b := Int.gcd_dvd_right p (1-t)
    have c := dvd_add b (dvd_trans a h)
    rw [sub_add_cancel] at c
    exact_mod_cast (Int.eq_one_of_dvd_one (by omega) c)
  have f : Int.gcd p t = p.natAbs := by
    obtain ⟨k,rfl⟩ := h
    simp
  simp [diff,e,f]

theorem paired {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) :
    (∑ i, ∑ j, a i * b j) = (∑ i, a i) * (∑ j, b j) := by
  simp_rw [← Finset.mul_sum, Finset.sum_mul]

theorem count (v a b p : ℕ) (h : v = a+b) (e : b=p*a) :
    v = (p+1)*a := by rw [h,e]; ring

theorem expense (a b c d H : ℝ) (ha : |a| ≤ H) (hd : |d| ≤ H) :
    |a*b-c*d| ≤ H*(|b-d|+|a-c|) := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_add, mul_comm H |a-c|]
  exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

theorem commonShift (y t : ℝ) :
    y^2+(1-t)^2-(y^2+t^2) = 1-2*t := by ring

#print axioms flip
#print axioms meanZero
#print axioms hit
#print axioms paired
#print axioms count
#print axioms expense
#print axioms commonShift

end BOC.HeightCrestedJay
