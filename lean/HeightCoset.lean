import Mathlib

namespace BOC.HeightCoset

open Finset

theorem kill {ι : Type*} [Fintype ι] (f : ι → ℝ) (e : Equiv.Perm ι)
    (h : ∀ i, f (e i) = - f i) : ∑ i, f i = 0 := by
  have h1 := Equiv.sum_comp e f
  simp_rw [h, sum_neg_distrib] at h1
  linarith

theorem average {ι κ : Type*} [Fintype ι] [Fintype κ] (W : ι → κ → ℝ) (v : κ → ℝ) :
    ∑ i, ∑ k, W i k * v k = ∑ k, (∑ i, W i k)*v k := by
  rw [sum_comm]
  simp_rw [sum_mul]

theorem mass {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ι → ℝ) (b : ℝ)
    (hx : ∀ i, 0 ≤ x i) (ha : ∀ i, |a i| ≤ 1) (h : ∑ i, x i ≤ b) :
    |∑ i, a i*x i| ≤ b := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ h
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hx i)]
  exact mul_le_of_le_one_left (hx i) (ha i)

theorem reserve (x y : ℝ) (h : |x-y| ≤ 1/65536) (g : y ≤ -1/3000) :
    65536*x < -20 := by linarith [le_abs_self (x-y)]

theorem good (x y : ℝ) (h : |x-y| ≤ 1/65536) (g : 0 ≤ y) :
    -2 ≤ 65536*x - 1 := by linarith [neg_le_abs (x-y)]

theorem density (h d r v : ℝ) (hr : 0 < r) (hd : |d*v| ≤ h/2) :
    h/(2*r^2) ≤ (h-d*v)/r^2 ∧ (h-d*v)/r^2 ≤ 3*h/(2*r^2) := by
  obtain ⟨lo,hi⟩ := abs_le.mp hd
  constructor <;> field_simp <;> linarith

theorem outer {ι : Type*} [Fintype ι] (a b x y : ι → ℝ) :
    ∑ i, ∑ j, a i * (x i * y j) * b j = (∑ i, a i*x i)*(∑ j, b j*y j) := by
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem preserve (h d r : ℝ) (hr : 0 < r) :
    (h-d)+2*r*((h+d)/r)+(h-d)=4*h := by field_simp; ring

theorem label (x m : ℝ) (hm : 2 ≤ m) (hx : 0 ≤ x) :
    x/(m*(m-1)) ≤ 2*x/m^2 := by
  have hp : 0 < m := by linarith
  have hg : 0 < m-1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hx (mul_nonneg hp.le (show 0 ≤ m-2 by linarith))]

theorem hide (f q d : ℝ) : (f-d)-(q-d)=f-q := by ring

#print axioms kill
#print axioms average
#print axioms mass
#print axioms reserve
#print axioms good
#print axioms density
#print axioms outer
#print axioms preserve
#print axioms label
#print axioms hide

end BOC.HeightCoset
