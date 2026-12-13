import Mathlib

open Finset

namespace BOC.CyclicSplit

variable {ι : Type*}

def pair (s : Finset ι) (x y : ι → ℝ) : ℝ := ∑ i ∈ s, x i * y i

noncomputable def evenPart (x y : ι → ℝ) (i : ι) : ℝ := (x i + y i) / 2

noncomputable def oddPart (x y : ι → ℝ) (i : ι) : ℝ := (x i - y i) / 2

/-- Here x and y can already be differences along translated edges. -/
theorem signed (s : Finset ι) (x y : ι → ℝ) :
    pair s (evenPart x y) (evenPart x y) - pair s (oddPart x y) (oddPart x y) =
    pair s x y := by
  unfold pair evenPart oddPart
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem total (s : Finset ι) (x y : ι → ℝ) (h : pair s x x = pair s y y) :
    pair s (evenPart x y) (evenPart x y) + pair s (oddPart x y) (oddPart x y) =
    pair s x x := by
  calc
    _ = (pair s x x + pair s y y) / 2 := by
      unfold pair evenPart oddPart
      rw [← sum_add_distrib, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← h]; ring

/-- A residual pairing when the two model tests have controlled errors. -/
theorem removeModel (s : Finset ι) (p q v w : ι → ℝ) (a b : ℝ)
    (h₁ : |pair s (p - v) w| ≤ a) (h₂ : |pair s v (q - w)| ≤ b) :
    |pair s (p - v) (q - w) - (pair s p q - pair s v w)| ≤ a + b := by
  have h : pair s (p - v) (q - w) - (pair s p q - pair s v w) =
      -(pair s (p - v) w + pair s v (q - w)) := by
    simp only [pair, Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h, abs_neg]
  exact le_trans (abs_add_le _ _) (add_le_add h₁ h₂)

/-- On a prime coordinate, averaging the local factor over the units and
    multiplying two translated factors over the whole group agree. -/
theorem primeFactor {p : ℝ} (h : 2 ≤ p) :
    ((p-1) * (1/(p-1))^2 + 1) / p = 1/(p-1) ∧
    ((p-2) * (1/(p-1))^2 - 2/(p-1)) / p =
      ((p-2) / (p-1) - 1) / (p-1) ∧
    ((p-2) / (p-1) - 1) / (p-1) = -1/(p-1)^2 := by
  have hp : 0 < p := by linarith
  have hm : 0 < p - 1 := by linarith
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- Even and odd masses lie at equal distance from half their sum. -/
theorem halves {e o t u δ : ℝ} (ht : e + o = t) (hu : |e - o - u| ≤ δ) :
    |e - (t + u)/2| ≤ δ/2 ∧ |o - (t - u)/2| ≤ δ/2 := by
  rw [abs_le] at hu
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- An error bound for all test functions g yields an approximate minimizer v. -/
theorem stability (s : Finset ι) (p v g : ι → ℝ) (ε : ℝ)
    (h : |pair s (p - v) (v - g)| ≤ ε) :
    |pair s (p - g) (p - g) - pair s (p - v) (p - v) -
      pair s (v - g) (v - g)| ≤ 2 * ε := by
  have e : pair s (p - g) (p - g) - pair s (p - v) (p - v) -
      pair s (v - g) (v - g) = 2 * pair s (p - v) (v - g) := by
    simp only [pair, Pi.sub_apply, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end BOC.CyclicSplit

#print axioms BOC.CyclicSplit.signed
#print axioms BOC.CyclicSplit.total
#print axioms BOC.CyclicSplit.removeModel
#print axioms BOC.CyclicSplit.primeFactor
#print axioms BOC.CyclicSplit.halves
#print axioms BOC.CyclicSplit.stability
