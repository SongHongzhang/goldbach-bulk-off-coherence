import Mathlib

noncomputable section
namespace BOC.PeakCount

open Finset

theorem dual {ι : Type*} (s : Finset ι) (u v g w z : ι → ℝ)
    {a e : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ s, v i + g i ≤ u i + a * (w i-z i))
    (hb : (∑ i ∈ s, w i) - ∑ i ∈ s, z i ≤ e) :
    (∑ i ∈ s, v i) + (∑ i ∈ s, g i) - a*e ≤ ∑ i ∈ s, u i := by
  have hh := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib] at hh
  linarith [mul_le_mul_of_nonneg_left hb ha]

theorem partition {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ A ∈ s.powerset, Real.exp (-(∑ i ∈ A, g i))) ≤
       Real.exp (∑ i ∈ s, Real.exp (-g i)) := by
  have he : (∑ A ∈ s.powerset, Real.exp (-(∑ i ∈ A, g i))) =
      ∏ i ∈ s, (1 + Real.exp (-g i)) := by
    rw [prod_one_add]
    refine sum_congr rfl (fun A _ => ?_)
    rw [← sum_neg_distrib, Real.exp_sum]
  rw [he, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => by positivity)
    (fun i _ => by linarith [Real.add_one_le_exp (Real.exp (-g i))])

theorem price {x y l k : ℝ} (hx : 0 < x)
    (hk : 0 ≤ k) :
    l*(x-y)/x ≤ (l + k) - y*l/x := by
  field_simp
  nlinarith

theorem shifted {b d h : ℝ} :
    (d-(b*d+d^2)*h) + (b*(d-(b*d+d^2)*h)+(d-(b*d+d^2)*h)^2)*h - d =
      h^2*(b*d+d^2)*(-b-2*d+(b*d+d^2)*h) := by ring

theorem signed (g a b h r s d : ℝ) :
    g*(h-r+s)-(a*h+b-d) =
    (g-a)*h - (g-1)*d - b + g*(d-r+s) := by ring

theorem squareTail {ι : Type*} (A : Finset ι) (f : ι → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (h : ∀ i ∈ A, x ≤ |f i|) :
    A.card * x^2 ≤ ∑ i ∈ A, f i ^ 2 := by
  have hh := sum_le_sum (s := A) (fun i hi => pow_le_pow_left₀ hx (h i hi) 2)
  simpa only [sum_const, nsmul_eq_mul, sq_abs] using hh

end BOC.PeakCount
#print axioms BOC.PeakCount.dual
#print axioms BOC.PeakCount.partition
#print axioms BOC.PeakCount.price
#print axioms BOC.PeakCount.shifted
#print axioms BOC.PeakCount.signed
#print axioms BOC.PeakCount.squareTail
