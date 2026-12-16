import Mathlib
namespace BOC.HeightSeriema
open Finset

theorem tilt (a b r m : ℝ) (hs : a+b=1-m) (hr : r=1-2*m)
    (u : r/2 ≤ a) (v : r/2 ≤ b) :
    r ≤ 4*a*b := by
  have h : (a-b)^2 ≤ m^2 := by
    apply sq_le_sq.mpr
    exact (abs_le.mpr ⟨by linarith,by linarith⟩).trans (le_abs_self m)
  nlinarith

theorem residual (a b r m x y : ℝ) (hs : a+b=1-m) (hr : r=1-2*m)
    (he : 4*a*b*y^2=r) (hx : x^2+y^2=1) :
    ((a+b)*x)^2+((a-b)*y)^2=m^2 := by
  have h : (a+b)^2=m^2+r := by rw [hs,hr]; ring
  linear_combination (a+b)^2*hx - he + h

theorem twoSigns (z w : ℂ) : 2*‖w‖ ≤ ‖z+w‖+‖z-w‖ := by
  have k := norm_sub_le (z+w) (z-w)
  rw [show z+w-(z-w)=2*w by ring, norm_mul] at k
  simpa using k

theorem budget (b t r : ℝ) (hu : b ≤ 1/2) (ht : 0 ≤ t)
    (he : t ≤ r) : b-r ≤ b*(1-t) := by nlinarith

theorem moment (A L U V : ℂ) :
    A*U^2-L*V^2-U*(A*U-L*V)=L*V*(U-V) := by ring

theorem chord (z : ℂ) (h : ‖z‖=1) : ‖z-1‖^2=2*(1-z.re) := by
  have u := Complex.sq_norm z
  rw [h,Complex.normSq_apply] at u
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  nlinarith

theorem slack (r m : ℝ) (hm : m < 1) (hr : r = 1-2*m) :
    1-m/(1-m)=r/(1-m) := by
  have h : 0 < 1-m := by linarith
  rw [hr]
  field_simp
  ring

theorem variance {ι : Type*} (s : Finset ι) (a x : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h : ∑ i ∈ s, a i=1) :
    (∑ i ∈ s, a i*x i)^2 ≤ ∑ i ∈ s, a i*(x i)^2 := by
  let u := ∑ i ∈ s, a i*x i
  have v : 0 ≤ ∑ i ∈ s, a i*(x i-u)^2 :=
    sum_nonneg (fun i hi => mul_nonneg (ha i hi) (sq_nonneg _))
  simp_rw [show ∀ i, a i*(x i-u)^2=a i*(x i)^2-2*(a i*x i)*u+a i*u^2
    from fun i => by ring, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h] at v
  unfold u at v
  linarith

#print axioms tilt
#print axioms residual
#print axioms twoSigns
#print axioms budget
#print axioms moment
#print axioms chord
#print axioms slack
#print axioms variance
end BOC.HeightSeriema
