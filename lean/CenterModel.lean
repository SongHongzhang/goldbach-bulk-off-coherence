import Mathlib

namespace BOC.CenterModel
open Finset

theorem mass {ι : Type*} (s : Finset ι) (w l : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hl : ∀ i ∈ s, 0 ≤ l i)
    (one : ∑ i ∈ s, w i = 1) {r : ℝ} (hr : 0 < r)
    (h : ∑ i ∈ s, w i*l i ≤ r) :
    1/2 ≤ ∑ i ∈ s.filter (fun i => l i ≤ 2*r), w i := by
  have a : 2*r*(∑ i ∈ s.filter (fun i => ¬ l i ≤ 2*r), w i) ≤
      ∑ i ∈ s, w i*l i := by
    rw [mul_sum, sum_filter]
    refine sum_le_sum fun i hi => ?_
    split
    next hh => rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_of_not_ge hh) (hw i hi)
    next => exact mul_nonneg (hw i hi) (hl i hi)
  have b := sum_filter_add_sum_filter_not s (fun i => l i ≤ 2*r) w
  rw [one] at b
  apply le_of_mul_le_mul_left _ hr
  nlinarith [congrArg (fun x : ℝ => r*x) b]

theorem strip {l a b t : ℝ} (h : |l-a| ≤ t) (g : l ≤ b) (e : b < a) :
    |b-a| ≤ t := by
  rw [abs_of_neg (by linarith : b-a < 0)]
  linarith [(abs_le.mp h).1]

theorem localSchur {a b h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    2*|a| * |b| ≤ (k/h)*a^2 + (h/k)*b^2 := by
  field_simp
  nlinarith [sq_nonneg (k*|a| - h*|b|), sq_abs a, sq_abs b,
    show (k*|a|)^2 = k^2*a^2 by rw [mul_pow, sq_abs],
    show (h*|b|)^2 = h^2*b^2 by rw [mul_pow, sq_abs]]

theorem kernel {ι : Type*} (s : Finset ι) (v : ι → ℝ) (a : ι → ι → ℝ)
    (D : ℝ) (hv : ∀ i ∈ s, 0 < v i)
    (ha : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ a i j)
    (hs : ∀ i ∈ s, ∀ j ∈ s, a i j = a j i)
    (hr : ∀ i ∈ s, ∑ j ∈ s, a i j * v j ≤ D * v i)
    (x : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, a i j * (|x i| * |x j|) ≤ D*∑ i ∈ s, x i ^ 2 := by
  let b (i j : ι) := (x i^2 / v i) * (a i j * v j)
  have hb : ∑ i ∈ s, ∑ j ∈ s, b i j ≤ D*∑ i ∈ s, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    dsimp [b]
    rw [← mul_sum]
    have hip := hv i hi
    calc
      _ ≤ (x i^2 / v i) * (D * v i) := mul_le_mul_of_nonneg_left (hr i hi) (by positivity)
      _ = _ := by field_simp
  have hh : 2*(∑ i ∈ s, ∑ j ∈ s, a i j * (|x i| * |x j|)) ≤
      ∑ i ∈ s, ∑ j ∈ s, (b i j + b j i) := by
    simp only [mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have g := mul_le_mul_of_nonneg_left
      (localSchur (a := x i) (b := x j) (hv i hi) (hv j hj)) (ha i hi j hj)
    dsimp [b]
    rw [hs j hj i hi]
    simp only [div_eq_mul_inv] at g ⊢
    linarith
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => b j i)] at hh
  linarith

end BOC.CenterModel
#print axioms BOC.CenterModel.mass
#print axioms BOC.CenterModel.strip
#print axioms BOC.CenterModel.localSchur
#print axioms BOC.CenterModel.kernel
