import Mathlib
namespace BOC.HeightBrant

theorem scalePair (p x y b : ℕ) (h : x+y=b) :
    p*x+p*y=p*b := by rw [← Nat.mul_add, h]

theorem support (p q x y : ℕ) (hq : Nat.Prime q) (h : q ≠ p)
    (hp : Nat.Prime p) (hx : Nat.Prime x) (hy : Nat.Prime y)
    (hxq : q < x) (hyq : q < y) : ¬ q ∣ (p*x)*(p*y) := by
  have a : ¬ q ∣ p := fun d => h ((Nat.prime_dvd_prime_iff_eq hq hp).mp d)
  have b : ¬ q ∣ x := fun d => hxq.ne ((Nat.prime_dvd_prime_iff_eq hq hx).mp d)
  have c : ¬ q ∣ y := fun d => hyq.ne ((Nat.prime_dvd_prime_iff_eq hq hy).mp d)
  simp only [hq.dvd_mul, a, b, c, or_self, not_false_eq_true]

theorem oneRoot (u p : ℝ) (hu : 0 ≤ u) (hp : 1 ≤ p) :
    |p*u-u| ≤ p*u + u := by
  rw [abs_le]
  constructor <;> nlinarith

theorem productLoss (p : ℝ) (hp : 2 < p) :
    (1-1/(p-1)^2)*((p-1)/(p-2))=p/(p-1) := by
  have a : p-1 ≠ 0 := by linarith
  have b : p-2 ≠ 0 := by linarith
  field_simp
  ring

theorem lowerMass {ι : Type*} (s : Finset ι) (M P : ι → ℝ) (a : ℝ)
    (h : ∀ i ∈ s, a * P i ≤ M i) :
    a * ∑ i ∈ s, P i ≤ ∑ i ∈ s, M i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem loss (x y t z : ℝ) (h : y ≤ x) (ht : 1/4 ≤ t) (hy : 0 ≤ y) :
    z - t*x ≤ z-y/4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (hy.trans h)]

theorem margin (b d t : ℝ) (h : b ≤ 1/1152) (hd : 1/2 ≤ d)
    (ht : 1/4 ≤ t) : b - t*d < -1/10 := by nlinarith

theorem required (b t d a : ℝ) (ht : 1/4 ≤ t) (ha : 0 ≤ a)
    (hd : a ≤ d) (h : 0 ≤ b-t*d) : a ≤ 4*b := by nlinarith

#print axioms scalePair
#print axioms support
#print axioms oneRoot
#print axioms productLoss
#print axioms lowerMass
#print axioms loss
#print axioms margin
#print axioms required
end BOC.HeightBrant
