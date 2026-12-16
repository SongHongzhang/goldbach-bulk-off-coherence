import Mathlib

namespace BOC.AxisPart
open Polynomial
variable {K : Type*} [Field K]

theorem divPair (H J : K[X]) (a : K) (hJ : J.Monic) :
    H /ₘ (J * (X - C a)) = (H /ₘ J) /ₘ (X - C a) := by
  let A := H /ₘ J
  let E : K[X] := X - C a
  have hE : E.Monic := monic_X_sub_C a
  apply (div_modByMonic_unique (A /ₘ E) (H %ₘ J + J * (A %ₘ E))
    (hJ.mul hE) ?_).1
  constructor
  · calc
      _ = H %ₘ J + J * (A %ₘ E + E * (A /ₘ E)) := by ring
      _ = H := by rw [modByMonic_add_div]; exact modByMonic_add_div _ _
  · apply lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · apply lt_of_lt_of_le (degree_modByMonic_lt H hJ)
      rw [degree_mul, show E.degree = 1 from degree_X_sub_C a]
      exact le_add_of_nonneg_right zero_le_one
    · rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hJ.ne_zero)
        (degree_modByMonic_lt A hE)

theorem difference (A : K[X]) (a : K) :
    C (A.eval a) + (X - C a) * (A /ₘ (X - C a)) = A := by
  rw [← modByMonic_X_sub_C_eq_C_eval]
  exact modByMonic_add_div _ _

theorem step (A : K[X]) (a : K) (i : ℕ) :
    (A /ₘ (X - C a)).coeff i =
    A.coeff (i+1) + a * (A /ₘ (X - C a)).coeff (i+1) := by
  have h := congrArg (fun p : K[X] => p.coeff (i+1)) (difference A a)
  simp only [coeff_add, coeff_C, Nat.succ_ne_zero, ite_false, zero_add,
    sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul] at h
  linear_combination h

theorem width (H J : K[X]) (hJ : J.Monic) (a : K) :
    (H /ₘ (J * (X - C a))).natDegree = H.natDegree - J.natDegree - 1 := by
  rw [divPair H J a hJ, natDegree_divByMonic _ (monic_X_sub_C _),
      natDegree_divByMonic _ hJ, natDegree_X_sub_C]

theorem separate {F V W C₁ C₂ : K[X]} {s : ℕ}
    (e : V*C₂ + X^s*C₁*W = F) (hf : F.natDegree < s)
    (hw : W ≠ 0) (hc : C₁ ≠ 0) :
    s ≤ V.natDegree + C₂.natDegree := by
  have h : X^s*C₁*W = F - V*C₂ := by rw [← e]; ring
  have l := natDegree_sub_le F (V*C₂)
  rw [← h, natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hc) hw,
    natDegree_mul (pow_ne_zero _ X_ne_zero) hc, natDegree_X_pow] at l
  have := natDegree_mul_le (p := V) (q := C₂)
  omega

theorem large {E V J : K[X]} (hJ : J.Monic) (he : E ≠ 0) (hv : V ≠ 0)
    (h : J.natDegree ≤ E.natDegree + V.natDegree) :
    (E*V) /ₘ J ≠ 0 := by
  rw [Ne, divByMonic_eq_zero_iff hJ, not_lt, degree_eq_natDegree hJ.ne_zero,
    degree_eq_natDegree (mul_ne_zero he hv), natDegree_mul he hv]
  exact_mod_cast h

theorem decrease (s c d e T : ℕ) (hc : c + d ≤ T) (hs : s ≤ e + d) :
    s + c ≤ T + e := by omega

#print axioms divPair
#print axioms difference
#print axioms step
#print axioms width
#print axioms separate
#print axioms large
#print axioms decrease
end BOC.AxisPart
