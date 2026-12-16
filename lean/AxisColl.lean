import Mathlib

namespace BOC.AxisColl
open Polynomial Finset

variable {K : Type*} [Field K]

theorem reduced {R H F : K[X]} (h : IsCoprime R H) (hf : F ≠ 0) (A : K[X]) :
    F*H ∣ F*R*A ↔ H ∣ A := by
  rw [mul_assoc, mul_dvd_mul_iff_left hf]
  exact ⟨h.symm.dvd_of_dvd_mul_left, fun he => dvd_mul_of_dvd_right he _⟩

theorem cutoff {A F : K[X]} (hf : F ≠ 0) (ha : A ≠ 0) (a : ℕ) :
    (F*A).natDegree < a ↔ A.natDegree < a - F.natDegree := by
  rw [natDegree_mul hf ha]
  omega

theorem added (u v m : ℕ) : (u+m)-(v+m) = u-v := by omega

theorem loss {d g a : ℕ} (hg : g ≤ d) :
    (a - (d - g) > 0 ↔ d < a + g) ∧
    (a - (d-g) = a - min a (d-g)) := by omega

theorem window {a d g : ℕ} (hg : g ≤ d) (hr : a - min a (d-g) > 0) :
    d - a ≤ g := by omega

theorem thick {N D m : ℕ} (hn : D+1 ≤ N) (hm : m ≤ D) :
    min (m+1) N = m+1 := min_eq_left (by omega)

theorem overlap (S : Finset ℕ) (c : ℕ → ℝ) :
    (∑ x ∈ S, c x) ^ 2 ≤ S.card * ∑ x ∈ S, c x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) c

theorem unionBound {U B C L : ℝ} (h : 0 < B) (hu : 0 ≤ U)
    (h1 : B^2 ≤ U*L) (h2 : L ≤ C*B) : B ≤ C*U := by
  apply le_of_mul_le_mul_right _ h
  nlinarith [mul_le_mul_of_nonneg_left h2 hu]

theorem remove {T g B : ℝ} (h : 2*B ≤ T) (hx : g ≤ B) : B ≤ T-g := by linarith

theorem popular {U T C k s : ℝ} (h : k*s ≤ T) (he : T ≤ U*C*k + k*s/2)
    (hk : 0 < k) : s ≤ 2*U*C := by
  apply le_of_mul_le_mul_left _ hk
  nlinarith

#print axioms reduced
#print axioms cutoff
#print axioms added
#print axioms loss
#print axioms window
#print axioms thick
#print axioms overlap
#print axioms unionBound
#print axioms remove
#print axioms popular

end BOC.AxisColl
