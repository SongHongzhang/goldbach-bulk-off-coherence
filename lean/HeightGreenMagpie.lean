import Mathlib

namespace BOC.HeightGreenMagpie

theorem offset (p t h : ℤ) (ht : p ∣ t) (hs : p ∣ t+h) : p ∣ h :=
  (dvd_add_right ht).mp hs

theorem bias (x y h j : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    h / x + j / y = (y*h+x*j)/(x*y) := by
  field_simp

theorem layer (p x y v : ℕ) (hx : p ∣ x) (hy : p ∣ y)
    (hv : x+y = v) : p ∣ v := hv ▸ dvd_add hx hy

theorem cost {ι : Type*} [Fintype ι] (b c : ι → ℂ) (E : ℝ)
    (hb : ∀ i, ‖b i‖ ≤ E) :
    ‖∑ i, c i*b i‖ ≤ (∑ i, ‖c i‖)*E := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)

theorem inverseBound (x v e : ℝ) (h : x ≤ v+e) (he : e ≤ x/4) :
    3*x ≤ 4*v := by linarith

theorem synthesis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (u v : ι → ℂ)
    (h : (A * B).mulVec u = v) : A.mulVec (B.mulVec u) = v := by
  rwa [Matrix.mulVec_mulVec]

theorem combine (j f m : ℝ) (h : j = f-m) (n : ℝ) (hn : 0 < n)
    (he : (m-f)/n ≤ 1/2304) : -n/2304 ≤ j := by
  rw [div_le_iff₀ hn] at he
  linarith

#print axioms offset
#print axioms bias
#print axioms layer
#print axioms cost
#print axioms inverseBound
#print axioms synthesis
#print axioms combine

end BOC.HeightGreenMagpie
