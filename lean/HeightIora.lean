import Mathlib

namespace BOC.HeightIora

def diff (a : ℤ → ℝ) (d i : ℤ) := a (i-d) - a (i+d)

theorem reflection (a : ℤ → ℝ) (d n i : ℤ) :
    -diff a d (n-i) = diff (fun j => a (n-j)) d i := by
  simp only [diff]
  rw [show n-(i-d) = n-i+d by ring, show n-(i+d) = n-i-d by ring]
  ring

theorem support (n d i : ℤ) (a : ℤ → ℝ)
    (ha : ∀ j, j < 0 ∨ n < j → a j = 0)
    (hd : 0 ≤ d) (hd' : d ≤ n) (hi : i < -n ∨ 2*n < i) :
    diff a d i = 0 := by
  unfold diff
  rw [ha _ (by omega), ha _ (by omega), sub_zero]

theorem twoSteps (z w b : ℂ) :
    -((z-w)*b)^2 = (2*z*w-z^2-w^2)*b^2 := by ring

theorem phase (t : ℝ) : 4 * Real.sin t ^ 2 = 2*(1-Real.cos (2*t)) := by
  rw [Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq t]

theorem signedHalf (u v : ℝ) : u*(-v) = ((u-v)/2)^2-((u+v)/2)^2 := by ring

theorem gain (p q r : ℝ) (h : p+q+r=1) : p-q = 2*p-1+r := by linarith

variable {ι : Type*} [Fintype ι]

theorem parityEnergy (a b : ι → ℝ) :
    (∑ i, a i*(-b i)) =
    (∑ i, ((a i-b i)/2)^2) - ∑ i, ((a i+b i)/2)^2 := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => signedHalf _ _

theorem compare (x y f g : ι → ℝ) (U : ι → ι)
    (hf : ∀ i, f i = x i - y i) (hg : ∀ i, g i = - f (U i)) :
    (∑ i, f i*g i) =
      ∑ i, (x i*y (U i) + y i*x (U i) - x i*x (U i) - y i*y (U i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hg, hf, hf]
  ring

theorem margin (H b J : ℝ) (hH : 0 < H)
    (hb : -(1:ℝ)/(1152*Real.pi*H) ≤ b)
    (he : |J-Real.pi*H*b/2| ≤ 1/4608) : -(1:ℝ)/1152 ≤ J := by
  have hp := Real.pi_pos
  have hh := (div_le_iff₀ (by positivity : (0:ℝ) < 1152*Real.pi*H)).mp hb
  linarith [(abs_le.mp he).1]

#print axioms reflection
#print axioms support
#print axioms twoSteps
#print axioms phase
#print axioms signedHalf
#print axioms gain
#print axioms parityEnergy
#print axioms compare
#print axioms margin

end BOC.HeightIora
