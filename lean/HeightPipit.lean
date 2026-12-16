import Mathlib

namespace BOC.HeightPipit

variable {ι : Type*} [Fintype ι]

theorem transfer (K : ι → ι → ℝ) (e b : ι → ℝ) :
    (∑ i, b i * (e i - ∑ j, K i j * e j)) =
    ∑ j, (b j - ∑ i, K i j * b i) * e j := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem shrink (x u d : ℝ) (hx : |x| = 1) (hd' : d ≤ 1)
    (hu : |u| ≤ d) : |(1-d)*x-u| ≤ 1 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, hx, abs_of_nonneg (sub_nonneg.mpr hd')]
  linarith

theorem flip (x m : ℝ) (hx : x^2 = 1) (hm : |m| ≤ 1) :
    0 ≤ (1-x*m)/2 ∧ (1-x*m)/2 ≤ 1 ∧
    (1-(1-x*m)/2)*x + (1-x*m)/2*(-x) = m := by
  rcases sq_eq_one_iff.mp hx with rfl | rfl <;> rcases abs_le.mp hm with ⟨hl,hr⟩ <;>
    exact ⟨by linarith, by linarith, by ring⟩

theorem rare (x u d : ℝ) (hx : x^2 = 1) (hu : |u| ≤ d) :
    (1-x*((1-d)*x-u))/2 ≤ d := by
  rcases sq_eq_one_iff.mp hx with rfl | rfl <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]

theorem noise (x m d : ℝ) (hx : x^2 = 1) (h : (1-x*m)/2 ≤ d) :
    (1+m)/2*(1-m)^2+(1-m)/2*(-1-m)^2 ≤ 4*d := by
  calc
    _ = 1-m^2 := by ring
    _ ≤ 4*d := by nlinarith [sq_nonneg (x-m)]

theorem normCost (v k : ι → ℝ) (h : (∑ i, (k i)^2) ≤ ∑ i, v i*k i) :
    (∑ i, (v i-k i)^2) ≤ ∑ i, (v i)^2 := by
  simp_rw [show ∀ i, (v i-k i)^2=(v i)^2-2*(v i*k i)+(k i)^2 from fun i => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [show 0 ≤ ∑ i, (k i)^2 from Finset.sum_nonneg fun _ _ => sq_nonneg _]

theorem covariance (a v k : ι → ℝ) (d : ℝ) :
    (∑ i, a i*((1-d)*v i-k i)) =
    (∑ i, a i*v i) - (∑ i, a i*k i) - d*(∑ i, a i*v i) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem noChange (x y t : ℝ) (hx : t < |x|) (hy : |y-x| ≤ t) :
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  rcases lt_abs.mp hx with h | h <;> rcases abs_le.mp hy with ⟨h₁,h₂⟩ <;>
    constructor <;> constructor <;> intro <;> linarith

theorem direction (p H J : ℝ) (hH : 0 < H)
    (h : 1/2 - 1/(2304*Real.pi*H) ≤ p)
    (he : |J - Real.pi*H*(p-1/2)| ≤ 1/4608) : -(1:ℝ)/1152 ≤ J := by
  have hp := Real.pi_pos
  have ht : 1/2-p ≤ 1/(2304*Real.pi*H) := by linarith
  have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 2304*Real.pi*H)).mp ht
  linarith [(abs_le.mp he).1]

#print axioms transfer
#print axioms shrink
#print axioms flip
#print axioms rare
#print axioms noise
#print axioms normCost
#print axioms covariance
#print axioms noChange
#print axioms direction

end BOC.HeightPipit
