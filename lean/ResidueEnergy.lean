import Mathlib

open Finset ComplexConjugate
noncomputable section
namespace BOC.ResidueEnergy

theorem cs {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have h := norm_sum_le s (fun i => a i * b i)
  simp_rw [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖))

/-- Sum over all target residues before opening the inner square. -/
theorem rotate {G ι : Type*} [Group G] [Fintype G] (s : Finset ι)
    (a : ι → ℂ) (x : ι → G) (B : ι → G → ℂ) :
    ∑ c : G, ‖∑ i ∈ s, a i * B i ((x i)⁻¹ * c)‖ ^ 2 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ∑ r : G, ‖B i r‖ ^ 2 := by
  calc
    _ ≤ ∑ c : G, (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖B i ((x i)⁻¹ * c)‖ ^ 2 :=
      sum_le_sum fun c _ => cs s a (fun i => B i ((x i)⁻¹ * c))
    _ = _ := by
      rw [← mul_sum, sum_comm (s := univ)]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      exact Fintype.sum_equiv (Equiv.mulLeft (x i)⁻¹) _ _ fun _ => rfl

/-- The sum of the squares on the fibres is a sum over pairs on one fibre. -/
theorem pairs {G ι : Type*} [Fintype G] [DecidableEq G]
    (s : Finset ι) (r : ι → G) (T : ι → ℂ) :
    ((∑ a : G, ‖∑ i ∈ s, if r i = a then T i else 0‖ ^ 2 : ℝ) : ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, if r i = r j then T i * conj (T j) else 0 := by
  have conjugate (i : ι) (a : G) :
      conj (if r i = a then T i else 0) = if r i = a then conj (T i) else 0 := by
    split <;> simp
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    conjugate, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [ite_mul, mul_ite, eq_comm]

theorem phase {l l' D k θ v : ℝ} (h : l-l' = D*v) (hd : 0 < D) :
    k*l*θ/D-k*l'*θ/D = k*v*θ := by
  field_simp
  rw [show l = D*v+l' by linarith]
  ring

theorem scale {K L q D : ℝ} (hk : 0 < K) (hl : 0 < L)
    (hq : 0 < q) (hd : 0 < D) :
    K*L*(K + K*(L/D)/q + L/D + q) =
      (K*L)^2/D * (D/L + 1/q + 1/K + q*D/(K*L)) := by
  field_simp

end BOC.ResidueEnergy

#print axioms BOC.ResidueEnergy.cs
#print axioms BOC.ResidueEnergy.rotate
#print axioms BOC.ResidueEnergy.pairs
#print axioms BOC.ResidueEnergy.phase
#print axioms BOC.ResidueEnergy.scale
