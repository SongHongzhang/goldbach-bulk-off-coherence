import Mathlib
namespace BOC.HeightWigeon

open Finset

theorem select (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    max (-x) 0 ≤ (1-x)/2 := by
  rw [max_le_iff]
  constructor <;> linarith

theorem phase (x y : ℝ) (h : x^2+y^2=1) :
    3+4*x+(x^2-y^2)=2*(1+x)^2 := by linear_combination -h

theorem positive (x y : ℝ) (h : x^2+y^2=1) :
    0 ≤ 3+4*x+(x^2-y^2) := by
  rw [phase x y h]
  positivity

theorem derivativeLoss (v w a t : ℝ) (h : a*t ≤ v)
    (hw : |v-w| ≤ a*t/2) : a*t/2 ≤ w := by
  linarith [(abs_le.mp hw).2]

theorem realCost (p : ℝ) (hp : 3 ≤ p) :
    2 / ((p-1)*(p-2)) ≤ 9/p^2 := by
  have h : 0 < p-2 := by linarith
  have g : 0 < p-1 := by linarith
  have e : 0 < p := by linarith
  field_simp
  nlinarith [sq_nonneg (p-3)]

theorem squareRoot (x h y : ℝ) (hx : 0 ≤ x) (h1 : 0 ≤ h) (h2 : 0 ≤ y)
    (hs : x^2 ≤ h*y) : x ≤ Real.sqrt h * Real.sqrt y := by
  rw [← Real.sqrt_mul h1]
  exact (Real.le_sqrt hx (mul_nonneg h1 h2)).mpr hs

theorem freqTail {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (M : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, M ≤ b i) :
    M * ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i * a i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hb i hi) (ha i hi)

theorem combine (t m a x y g : ℝ) (hx : |m-x| ≤ g) (hy : |a-y| ≤ g)
    (ht : x-y ≤ t) : m-a ≤ t+2*g := by
  linarith [(abs_le.mp hx).2,(abs_le.mp hy).1]

#print axioms select
#print axioms phase
#print axioms positive
#print axioms derivativeLoss
#print axioms realCost
#print axioms squareRoot
#print axioms freqTail
#print axioms combine
end BOC.HeightWigeon
