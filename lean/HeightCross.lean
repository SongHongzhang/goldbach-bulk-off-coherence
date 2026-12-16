import Mathlib

namespace BOC.HeightCross

open Finset
variable {ι : Type*} [Fintype ι]

theorem conditional (μ d D : ι → ℝ) (h : ∑ i, μ i = 1)
    (hp : ∀ i, 0 < μ i) (a b t : ℝ) (ht : 0 < t) :
    (∑ i, μ i * (b-a/t-d i/μ i + D i/(t*μ i))) =
    b - ∑ i, d i - (a - ∑ i, D i)/t := by
  have g : ∀ i, μ i * (b-a/t-d i/μ i+D i/(t*μ i)) =
      μ i*(b-a/t) - d i + D i/t := by
    intro i
    have := hp i
    field_simp
  simp_rw [g]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, h]
  ring

theorem orthogonal (μ g : ι → ℝ) (k : ι → ι → ℝ)
    (h : ∀ i, ∑ j, μ j * k i j = 0) :
    ∑ i, ∑ j, μ i * μ j * g i * k i j = 0 := by
  apply sum_eq_zero
  intro i _
  calc
    _ = ∑ j, (μ i*g i)*(μ j*k i j) := by
        apply sum_congr rfl
        intro j _
        ring
    _ = 0 := by rw [← mul_sum, h, mul_zero]

theorem coefficients (m a b : ℝ) (hm : 1 < m) :
    m*(2/m)^2*a + (m*(m-1)/2)*(2/(m*(m-1)))^2*b =
    4*a/m + 2*b/(m*(m-1)) := by
  have : 0 < m-1 := by linarith
  have : 0 < m := by linarith
  field_simp
  ring

theorem parsevalCap (μ : ι → ℝ) (h : ∀ i, 0 ≤ μ i)
    (a : ℝ) (hs : ∑ i, μ i = 1) (hf : ∀ i, μ i ≤ a) :
    ∑ i, (μ i)^2 ≤ a := by
  calc
    _ ≤ ∑ i, μ i*a := by
      apply sum_le_sum
      intro i _
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hf i) (h i)
    _ = a := by rw [← sum_mul, hs, one_mul]

theorem triple (x y z δ : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ≤ δ)
    (hd : 0 ≤ δ) : x*y*z ≤ δ/2*(x^2+y^2) := by
  calc
    _ ≤ x*y*δ := mul_le_mul_of_nonneg_left hz (mul_nonneg hx hy)
    _ ≤ _ := by nlinarith [mul_nonneg hd (sq_nonneg (x-y))]

theorem mainTerm (e A : ℝ) (ha : 0 < A) (h : |e| ≤ 1/(2*A)*A) :
    1/2 ≤ 1+e := by
  rw [show 1/(2*A)*A=1/2 by field_simp] at h
  linarith [(abs_le.mp h).1]

theorem proportion (x y z t : ℝ) (h : t ≤ x*y+(1-x)*z)
    (hz : z ≤ t/2) (hx : x ≤ 1) (hp : 0 ≤ x) (ht : 0 ≤ t) : t/2 ≤ x*y := by
  nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hx),
    mul_nonneg hp ht]

theorem variance (x y t : ℝ) (h : t ≤ x) (hy : y ≤ t/2)
    (ht : 0 ≤ t) : t^2/4 ≤ (x-y)^2 := by
  nlinarith [sq_le_sq₀ (by linarith : 0 ≤ t/2)
    (by linarith : 0 ≤ x-y) |>.mpr (show t/2 ≤ x-y by linarith)]

theorem optimal (x : ι → ℝ) (a : ℝ) :
    2*a*∑ i, x i - (Fintype.card ι : ℝ)*a^2 ≤ ∑ i, (x i)^2 := by
  have hc : ∑ _i : ι, a^2 = (Fintype.card ι : ℝ)*a^2 := by simp
  rw [← hc, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum (fun i _ => by nlinarith [sq_nonneg (x i-a)])

#print axioms conditional
#print axioms orthogonal
#print axioms coefficients
#print axioms parsevalCap
#print axioms triple
#print axioms mainTerm
#print axioms proportion
#print axioms variance
#print axioms optimal

end BOC.HeightCross
