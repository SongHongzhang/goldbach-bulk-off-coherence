import Mathlib

noncomputable section
namespace BOC.Anchor
open Finset

theorem contract {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (X : ι → κ → ℂ) (a : κ → ℂ) :
    ∑ i ∈ s, ‖∑ j ∈ u, X i j * a j‖^2 ≤
      (∑ i ∈ s, ∑ j ∈ u, ‖X i j‖^2) * ∑ j ∈ u, ‖a j‖^2 := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have h := norm_sum_le u (fun j => X i j * a j)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq u (fun j => ‖X i j‖) (fun j => ‖a j‖))

theorem triangle {x y z δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hd : 0 ≤ δ) (hs : δ ≤ 1/10)
    (hxy : |x*y-1| ≤ δ) (hxz : |x*z-1| ≤ δ) (hyz : |y*z-1| ≤ δ) :
    |x-1| ≤ 4*δ := by
  obtain ⟨h1,h2⟩ := abs_le.mp hxy
  obtain ⟨h3,h4⟩ := abs_le.mp hxz
  obtain ⟨h5,h6⟩ := abs_le.mp hyz
  have lp : (1-δ)*(1-δ) ≤ x*y*(x*z) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (mul_nonneg hx hy)
  have up : x*y*(x*z) ≤ (1+δ)*(1+δ) :=
    mul_le_mul (by linarith) (by linarith) (mul_nonneg hx hz) (by linarith)
  have pos : 0 < y*z := by linarith
  have lo : (1-4*δ)*(y*z) ≤ x^2*(y*z) := by
    have h := mul_le_mul_of_nonneg_left (show y*z ≤ 1+δ by linarith)
      (show 0 ≤ 1-4*δ by linarith)
    nlinarith [sq_nonneg δ]
  have hi : x^2*(y*z) ≤ (1+4*δ)*(y*z) := by
    have h := mul_le_mul_of_nonneg_left (show 1-δ ≤ y*z by linarith)
      (show 0 ≤ 1+4*δ by linarith)
    nlinarith [mul_nonneg hd (show 0 ≤ 1-10*δ by linarith)]
  have a := le_of_mul_le_mul_right lo pos
  have b := le_of_mul_le_mul_right hi pos
  rw [abs_le]
  constructor
  · by_contra! hc
    nlinarith
  · nlinarith [sq_nonneg (x-1)]

theorem align {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b : E) (w u : ℂ) (δ : ℝ)
    (hw : 1/2 ≤ ‖w‖) (hc : ‖w • b - a‖ ≤ δ * ‖a‖)
    (hp : ‖w*u-1‖ ≤ 10*δ) : ‖b - u • a‖ ≤ 22*δ*‖a‖ := by
  have he : w • (b - u • a) = (w • b - a) - (w*u-1) • a := by
    rw [smul_sub, sub_smul, mul_smul, one_smul]
    abel
  have h := norm_sub_le (w • b - a) ((w*u-1) • a)
  rw [← he, norm_smul, norm_smul] at h
  linarith [mul_le_mul_of_nonneg_right hp (norm_nonneg a),
    mul_le_mul_of_nonneg_right hw (norm_nonneg (b-u • a))]

theorem phase {w u : ℂ} {r δ : ℝ} (hr : 1/2 ≤ r)
    (he : |r-1| ≤ 4*δ) (hp : ‖(r:ℂ)*(w*u)-1‖ ≤ δ) :
    ‖w*u-1‖ ≤ 10*δ := by
  have h := norm_sub_le ((r:ℂ)*(w*u)-1) ((r:ℂ)-1)
  rw [show (r:ℂ)*(w*u)-1-((r:ℂ)-1) = (r:ℂ)*(w*u-1) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r),
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [Complex.ofReal_one] at h
  linarith [mul_le_mul_of_nonneg_right hr (norm_nonneg (w*u-1))]

theorem tangent {a b c d : ℂ} :
    ‖a * star d + b * star c‖^2 =
      ‖a‖^2*‖d‖^2 + ‖b‖^2*‖c‖^2 + 2*((a*star b)*(c*star d)).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem absorb {E d t s η : ℝ} (hd : 0 ≤ d)
    (h : s*d ≤ t + η*d + d^2) (hs : s-η-d ≥ E) : E*d ≤ t := by
  nlinarith [mul_le_mul_of_nonneg_right hs hd]

theorem perturb {E u : ℝ} : (1+u)^2*E - E = 2*u*E+u^2*E := by ring

end BOC.Anchor
#print axioms BOC.Anchor.contract
#print axioms BOC.Anchor.triangle
#print axioms BOC.Anchor.align
#print axioms BOC.Anchor.phase
#print axioms BOC.Anchor.tangent
#print axioms BOC.Anchor.absorb
#print axioms BOC.Anchor.perturb
