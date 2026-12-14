import Main
import JointDensity

open Finset
namespace BOC.HalfArc

theorem onLine {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (h : DirichletCharacter.LFunction χ ρ = 0)
    (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) : ρ.re = 1/2 :=
  LFunction_eq_zero_re q χ ρ h₀ h₁ h

theorem right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1/2 < z.re) (hp : χ ≠ 1 ∨ z ≠ 1) :
    DirichletCharacter.LFunction χ z ≠ 0 :=
  LFunction_ne_zero_of_half_lt_re q χ z hz hp

theorem product {z w : ℂ} {A : ℝ} (h : ‖z-w‖ ≤ A) :
    ‖z^2 - w^2‖^2 ≤ 2*A^2*(‖z‖^2 + ‖w‖^2) := by
  rw [sq_sub_sq, mul_comm (z+w), norm_mul, mul_pow]
  have hn := norm_add_le z w
  have hs : ‖z+w‖^2 ≤ 2*(‖z‖^2+‖w‖^2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, sq_nonneg (‖z‖-‖w‖)]
  calc
    _ ≤ A^2 * (2*(‖z‖^2 + ‖w‖^2)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h 2) hs (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem balance {q v X H : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v) (hH : 0 < H)
    (h₁ : q*H ≤ X) (h₂ : q*v ≤ X*H) :
    q*(Real.sqrt v + H)^2 ≤ 4*X*H := by
  have hh : (Real.sqrt v + H)^2 ≤ 2*(v + H^2) := by
    nlinarith [Real.sq_sqrt hv, sq_nonneg (Real.sqrt v - H)]
  nlinarith [mul_le_mul_of_nonneg_left hh hq, mul_le_mul_of_nonneg_right h₁ hH.le]

theorem sample {ι : Type*} (s : Finset ι) (a : ι → ℂ) {H V : ℝ}
    (hH : 0 ≤ H) (hc : (s.card : ℝ) ≤ V*H)
    (ha : ∑ i ∈ s, ‖a i‖^2 ≤ H) : ‖∑ i ∈ s, a i‖^2 ≤ V*H^2 := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s a) 2) ?_
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => ‖a i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans ?_
  calc
    _ ≤ (s.card : ℝ) * H := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
    _ ≤ V*H*H := mul_le_mul_of_nonneg_right hc hH
    _ = _ := by ring

end BOC.HalfArc

#print axioms BOC.HalfArc.onLine
#print axioms BOC.HalfArc.right
#print axioms BOC.HalfArc.product
#print axioms BOC.HalfArc.balance
#print axioms BOC.HalfArc.sample
