import Mathlib

open Finset ZMod
noncomputable section
namespace BOC.UnitAverage

/-- The two induced Gauss phases exactly remove the twist by the outside unit. -/
theorem untwist {G : Type*} [Group G] [Fintype G] (χ ψ : G →* ℂ)
    (r : G) (F : G → ℂ) :
    ∑ a : G, χ r⁻¹ * ψ r⁻¹ * (χ a * ψ a) * F (r⁻¹ * a) =
    ∑ a : G, χ a * ψ a * F a := by
  refine Fintype.sum_equiv (Equiv.mulLeft r⁻¹) _ _ ?_
  intro a
  change _ = χ (r⁻¹*a) * ψ (r⁻¹*a) * F (r⁻¹*a)
  rw [map_mul, map_mul]
  ring

variable {N : ℕ} [NeZero N]

theorem invert (g : ZMod N → ℂ) (y : ZMod N) :
    ∑ a : ZMod N, stdAddChar (a*y) * dft g a = (N:ℂ)*g y := by
  have h := congrFun (dft.symm_apply_apply g) y
  rw [invDFT_apply] at h
  simp only [smul_eq_mul] at h
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- The product keeps both Fourier phases. -/
theorem reflection (f g : ZMod N → ℂ) (m : ZMod N) :
    ∑ a : ZMod N, stdAddChar (a*m) * (dft f a * dft g a) =
    (N:ℂ) * ∑ x : ZMod N, f x * g (m-x) := by
  calc
    _ = ∑ a : ZMod N, ∑ x : ZMod N, f x * (stdAddChar (a*(m-x)) * dft g a) := by
      refine sum_congr rfl fun a _ => ?_
      rw [dft_apply f, sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [smul_eq_mul, show a*(m-x) = a*m + -(x*a) by ring, AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum, invert]
      ring

def allowed (m : ZMod N) : Finset (ZMod N) := by
  classical
  exact univ.filter fun x => IsUnit x ∧ IsUnit (m-x)

theorem support (χ ψ : DirichletCharacter ℂ N) (m : ZMod N) :
    ∑ x : ZMod N, χ x * ψ (m-x) =
      ∑ x ∈ allowed m, χ x * ψ (m-x) := by
  classical
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro x hx h
  simp [allowed] at h
  by_cases hu : IsUnit x
  · rw [ψ.map_nonunit (h hu), mul_zero]
  · rw [χ.map_nonunit hu, zero_mul]

theorem bound (χ ψ : DirichletCharacter ℂ N) (m : ZMod N) :
    ‖∑ x : ZMod N, χ x * ψ (m-x)‖ ≤ ((allowed m).card : ℝ) := by
  rw [support]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ allowed m, (1:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ψ.norm_le_one _)
    _ = _ := by simp

open ComplexConjugate

theorem gram (s : Finset (DirichletCharacter ℂ N)) (a : DirichletCharacter ℂ N → ℂ) :
    ∑ x : ZMod N, ‖∑ χ ∈ s, a χ * χ x‖^2 =
      (N.totient : ℝ) * ∑ χ ∈ s, ‖a χ‖^2 := by
  classical
  have ortho (χ ψ : DirichletCharacter ℂ N) :
      (∑ x : ZMod N, χ x * conj (ψ x)) = if ψ = χ then (N.totient : ℂ) else 0 := by
    have aux (x : ZMod N) : conj (ψ x) = ψ⁻¹ x := MulChar.star_apply' ψ x
    simp_rw [aux, ← MulChar.mul_apply]
    split_ifs with h
    · subst ψ
      rw [mul_inv_cancel, MulChar.sum_one_eq_card_units, card_units_eq_totient]
    · exact MulChar.sum_eq_zero_of_ne_one (mt mul_inv_eq_one.mp (Ne.symm h))
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun χ hχ => ?_
  rw [sum_comm]
  calc
    _ = ∑ ψ ∈ s, (a ψ * conj (a χ)) * ∑ x : ZMod N, ψ x * conj (χ x) := by
      refine sum_congr rfl fun ψ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      simp_rw [ortho, mul_ite, mul_zero]
      rw [sum_ite_eq, ite_eq_left hχ, mul_comm]

theorem product (s : Finset (DirichletCharacter ℂ N))
    (a b : DirichletCharacter ℂ N → ℂ) (m : ZMod N) :
    ‖∑ x : ZMod N, (∑ χ ∈ s, a χ * χ x) * (∑ ψ ∈ s, b ψ * ψ (m-x))‖^2 ≤
      ((N.totient : ℝ) * ∑ χ ∈ s, ‖a χ‖^2) *
      ((N.totient : ℝ) * ∑ ψ ∈ s, ‖b ψ‖^2) := by
  let f := fun x : ZMod N => ∑ χ ∈ s, a χ * χ x
  let g := fun x : ZMod N => ∑ ψ ∈ s, b ψ * ψ x
  have h := norm_sum_le univ (fun x => f x * g (m-x))
  simp_rw [norm_mul] at h
  refine ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖) (fun x => ‖g (m-x)‖))).trans_eq ?_
  have e : ∑ x, ‖g (m-x)‖^2 = ∑ x, ‖g x‖^2 :=
    Equiv.sum_comp (Equiv.subLeft m) (fun x => ‖g x‖^2)
  rw [e]
  exact congrArg₂ (· * ·) (gram s a) (gram s b)

end BOC.UnitAverage

#print axioms BOC.UnitAverage.untwist
#print axioms BOC.UnitAverage.invert
#print axioms BOC.UnitAverage.reflection
#print axioms BOC.UnitAverage.support
#print axioms BOC.UnitAverage.bound
#print axioms BOC.UnitAverage.gram
#print axioms BOC.UnitAverage.product
