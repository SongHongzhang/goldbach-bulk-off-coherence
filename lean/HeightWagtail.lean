import Mathlib

namespace BOC.HeightWagtail

variable {ι : Type*}

theorem commonFactor (s : Finset ι) (z : ι → ℝ) (t : ℝ) :
    (∏ i ∈ s, t*z i) = t^s.card * ∏ i ∈ s, z i := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem afterSigns [Fintype ι] (x y : ι → ℝ) (δ : ℝ)
    (h : ∀ z : ι → ℝ, (∀ i, |z i| ≤ 1) → |∑ i, z i*(x i-y i)| ≤ δ) :
    ∑ i, |x i-y i| ≤ δ := by
  let z (i : ι) : ℝ := if x i-y i < 0 then -1 else 1
  have hz : ∀ i, |z i| ≤ 1 := by intro i; unfold z; split <;> norm_num
  have he : ∀ i, z i*(x i-y i) = |x i-y i| := by
    intro i
    unfold z
    split
    · next h1 => rw [abs_of_neg h1, neg_one_mul]
    · next h1 => rw [abs_of_nonneg (le_of_not_gt h1), one_mul]
  simpa only [he] using (le_abs_self _).trans (h z hz)

theorem extract (b a e t : ℝ) (ht : 0 < t) (h : |t*b-a*t| ≤ e+2*t^3) :
    |b-a| ≤ e/t+2*t^2 := by
  rw [show t*b-a*t=(b-a)*t by ring, abs_mul, abs_of_pos ht] at h
  apply (mul_le_mul_iff_left₀ ht).mp
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  linarith

theorem derivativeCost (d b c e m : ℝ) (h : |d-b*c| ≤ e)
    (hc : |c| ≤ m) : |c*d-b*c^2| ≤ m*e := by
  rw [show c*d-b*c^2=c*(d-b*c) by ring, abs_mul]
  exact mul_le_mul hc h (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem signedReflection (a b q r : ℝ) :
    (a-q)*(b-r) = a*b - a*r - b*q + q*r := by ring

theorem overlapCost (a b q r : ℝ) :
    |(a-q)*(b-r)-a*b| ≤ |a| * |r|+|b| * |q|+|q| * |r| := by
  rw [show (a-q)*(b-r)-a*b=-(a*r)-b*q+q*r by ring, ← abs_mul, ← abs_mul, ← abs_mul]
  apply (abs_add_le _ _).trans
  gcongr
  simpa using abs_sub (-(a*r)) (b*q)

theorem separate (p q a b : ℝ) (h : 2*q-q^2=p) :
    a*(1-q)*((1-q)*b) = a*b-a*p*b := by rw [← h]; ring

theorem emptyCorrection (u v w : ℝ) (h : 2*u-v=w) :
    -2*u+v = -w := by linarith

#print axioms commonFactor
#print axioms afterSigns
#print axioms extract
#print axioms derivativeCost
#print axioms signedReflection
#print axioms overlapCost
#print axioms separate
#print axioms emptyCorrection

end BOC.HeightWagtail
