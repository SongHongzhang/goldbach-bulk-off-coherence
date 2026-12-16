import Mathlib

namespace BOC.AxisDual
open Polynomial

variable {K : Type*} [Field K]

def vanish (H A : K[X]) (a : ℕ) : Prop :=
  ∀ i : ℕ, i < a → ((A * X^i) % H).coeff (H.natDegree - 1) = 0

theorem shift {A : K[X]} (ha : A ≠ 0) (i : ℕ) :
    (A * X^i).natDegree = A.natDegree + i := by
  rw [natDegree_mul ha (pow_ne_zero i X_ne_zero), natDegree_X_pow]

theorem probe {A H : K[X]} (hH : H ≠ 0) (ha : A ≠ 0) (i : ℕ)
    (hi : A.natDegree + i < H.natDegree) :
    ((A * X^i) % H).coeff (H.natDegree - 1) = 0 ↔
    A.natDegree + i < H.natDegree - 1 := by
  rw [← shift ha] at hi ⊢
  rw [(Polynomial.mod_eq_self_iff hH).mpr (degree_lt_degree hi)]
  refine ⟨fun h => ?_, coeff_eq_zero_of_natDegree_lt⟩
  by_contra! he
  have eq : H.natDegree - 1 = (A * X^i).natDegree := by omega
  rw [eq, coeff_natDegree, leadingCoeff_eq_zero] at h
  exact mul_ne_zero ha (pow_ne_zero i X_ne_zero) h

theorem criterion {A H : K[X]} (hH : H ≠ 0) (h : A.degree < H.degree) (a : ℕ) :
    vanish H A a ↔ A = 0 ∨ A.natDegree + a < H.natDegree := by
  by_cases ha : A = 0
  · simp [ha, vanish]
  have lt := natDegree_lt_natDegree ha h
  rw [or_iff_right ha]
  constructor
  · intro hv
    by_contra! hn
    let i := H.natDegree - 1 - A.natDegree
    have hi : A.natDegree + i < H.natDegree := by unfold i; omega
    have ht := (probe hH ha i hi).mp (hv i (by unfold i; omega))
    unfold i at ht
    omega
  · intro hs i hi
    exact (probe hH ha i (by omega)).mpr (by omega)

theorem residue {H R B : K[X]} (i : ℕ) :
    ((R * B) % H * X^i) % H = (R * B * X^i) % H := by
  apply Polynomial.mod_eq_of_dvd_sub
  rw [← sub_mul, EuclideanDomain.mod_eq_sub_mul_div]
  exact ⟨-((R * B) / H) * X^i, by ring⟩

theorem denominator {H R B D F : K[X]} (hH : H ≠ 0) (hB : B ≠ 0)
    (hb : B.degree < H.degree) (hr : IsCoprime R H) (hd : H = D * F)
    (hx : D ∣ B) {a : ℕ} (hv : vanish H ((R * B) % H) a) :
    a < F.natDegree := by
  have hn : (R * B) % H ≠ 0 := by
    intro hz
    have hdiv : H ∣ R * B := ⟨(R * B) / H, by
      simpa [hz] using (EuclideanDomain.mod_add_div (R * B) H).symm⟩
    exact (not_le.mpr hb) (degree_le_of_dvd (hr.symm.dvd_of_dvd_mul_left hdiv) hB)
  have hs := ((criterion hH (degree_mod_lt _ hH) a).mp hv).resolve_left hn
  have hdh : D ∣ H := ⟨F,hd⟩
  have hdv := (EuclideanDomain.dvd_mod_iff hdh).mpr (dvd_mul_of_dvd_right hx R)
  have hw := degree_le_of_dvd hdv hn
  have hd0 : D ≠ 0 := left_ne_zero_of_mul (hd ▸ hH : D * F ≠ 0)
  have hf0 : F ≠ 0 := right_ne_zero_of_mul (hd ▸ hH : D * F ≠ 0)
  rw [degree_eq_natDegree hd0, degree_eq_natDegree hn] at hw
  have hle : D.natDegree ≤ ((R * B) % H).natDegree := by exact_mod_cast hw
  have ht : H.natDegree = D.natDegree + F.natDegree := by rw [hd, natDegree_mul hd0 hf0]
  omega

theorem blocks {j a N e : ℕ} (hn : 0 < N) (ha : N ≤ a)
    (he : j < e*N + a) : ∃ k ≤ e, k*N ≤ j ∧ j < k*N + a := by
  refine ⟨min e (j / N), min_le_left _ _, ?_, ?_⟩
  · exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  · rcases le_total e (j/N) with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      have := Nat.mod_add_div j N
      have := Nat.mod_lt j hn
      rw [Nat.mul_comm (j/N)]
      omega

theorem budget (d a e l : ℕ) :
    a * (e + l + 1) < d * (l + 1) ↔ a * e < (d - a) * (l + 1) := by
  rw [Nat.sub_mul, Nat.lt_sub_iff_add_lt]
  ring_nf

#print axioms shift
#print axioms probe
#print axioms criterion
#print axioms residue
#print axioms denominator
#print axioms blocks
#print axioms budget

end BOC.AxisDual
