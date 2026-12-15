import Mathlib

namespace BOC.RoughGauge
open Finset

theorem localMean (p : ℝ) (hp : p ≠ 0) :
    (p-1)/p + (1-1/p)*(-1) = 0 := by field_simp; ring

theorem localVar (p : ℝ) (hp : p ≠ 0) :
    (p-1)^2/p + (1-1/p)*(-1)^2 = p-1 := by field_simp; ring

theorem complete {ι : Type*} (s : Finset ι) (a b w : ι → ℝ) (t : ℝ) :
    ∑ i ∈ s, w i * (a i - t*b i)^2 =
    (∑ i ∈ s, w i * (a i)^2) - 2*t*(∑ i ∈ s, w i*a i*b i) +
    t^2*(∑ i ∈ s, w i * (b i)^2) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem least {ι : Type*} (s : Finset ι) (a b w : ι → ℝ) (t : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∑ i ∈ s, w i*a i*b i = t*∑ i ∈ s, w i*(b i)^2) :
    t^2*(∑ i ∈ s, w i*(b i)^2) ≤ ∑ i ∈ s, w i*(a i)^2 := by
  have hi : 0 ≤ ∑ i ∈ s, w i * (a i-t*b i)^2 :=
    sum_nonneg fun i h' => mul_nonneg (hw i h') (sq_nonneg _)
  rw [complete, h] at hi
  linarith

theorem vanish (a p u : ℝ) (h : u ≠ 1) :
    a-p-(a-p)/(1-u)*(1-u) = 0 := by
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h)), sub_self]

theorem shift (a b x y c d : ℝ) :
    (a-c*x)*(b-d*y)-a*b = -c*x*b-d*y*a+c*d*x*y := by ring

theorem energy (m a g : ℝ) :
    m*(a^2 + (1-a)^2/g)-1 = m*a^2-1+m*(1-a)^2/g := by ring

theorem transform (f a b x : ℝ) :
    (f-a)-(f-b)-(b-a)*x=(b-a)*(1-x) := by ring

end BOC.RoughGauge
#print axioms BOC.RoughGauge.localMean
#print axioms BOC.RoughGauge.localVar
#print axioms BOC.RoughGauge.complete
#print axioms BOC.RoughGauge.least
#print axioms BOC.RoughGauge.vanish
#print axioms BOC.RoughGauge.shift
#print axioms BOC.RoughGauge.energy
#print axioms BOC.RoughGauge.transform
