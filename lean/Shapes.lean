import Mathlib

open Finset

namespace BOC.Shapes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mark a coordinate on each side of a subset. -/
theorem marks (v : ι → ℝ) (hv : ∑ i, v i = 1)
    (a : Finset ι) (z : ℝ) :
    (∑ i ∈ a, v i) * (1 - ∑ i ∈ a, v i) * z =
      ∑ i ∈ a, ∑ j ∈ aᶜ, v i * v j * z := by
  have h : 1 - (∑ i ∈ a, v i) = ∑ j ∈ aᶜ, v j := by
    have e := sum_add_sum_compl a v
    rw [hv] at e
    linarith
  rw [h, sum_mul, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, sum_mul]

/-- Complementation acts by the parity of the layer. -/
theorem mirror (v : ι → ℝ) (hv : ∑ i, v i = 1) (f : ℝ → ℝ) :
    (∑ a : Finset ι, (-1:ℝ)^a.card * f (1 - ∑ i ∈ a, v i)) =
      (-1:ℝ)^(Fintype.card ι) * ∑ a : Finset ι, (-1:ℝ)^a.card * f (∑ i ∈ a, v i) := by
  let e : Equiv.Perm (Finset ι) := ⟨fun a => aᶜ, fun a => aᶜ,
    fun _ => compl_compl _, fun _ => compl_compl _⟩
  rw [← Equiv.sum_comp e (fun a : Finset ι => (-1:ℝ)^a.card * f (1 - ∑ i ∈ a, v i)), mul_sum]
  apply sum_congr rfl
  intro a _
  change (-1:ℝ)^aᶜ.card * f (1 - ∑ i ∈ aᶜ, v i) = _
  have h : 1 - (∑ i ∈ aᶜ, v i) = ∑ i ∈ a, v i := by
    have he := sum_add_sum_compl a v
    rw [hv] at he
    linarith
  have hs : (-1:ℝ)^(Fintype.card ι) * (-1:ℝ)^a.card = (-1:ℝ)^aᶜ.card := by
    have hc : Fintype.card ι = aᶜ.card + a.card := by
      rw [card_compl]
      exact (Nat.sub_add_cancel (card_le_univ a)).symm
    rw [hc, pow_add, mul_assoc, ← sq, ← pow_mul, mul_comm a.card, pow_mul]
    norm_num
  rw [h, ← mul_assoc, hs]

/-- Any centered column kills the perturbation, independently in each row. -/
theorem row {α : Type*} (s : Finset α) (w l : α → ℝ) (c : ℝ)
    (h : ∑ i ∈ s, l i * w i = 0) :
    ∑ i ∈ s, (1 + c * l i) * w i = ∑ i ∈ s, w i := by
  simp_rw [add_mul, one_mul, mul_assoc]
  rw [sum_add_distrib, ← mul_sum, h, mul_zero, add_zero]

/-- Numeric identity used to extract the mixed second moment. -/
theorem kernel {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    (s+a)*(s+b)/(s*(s+a+b)) - 1 = a*b/(s*(s+a+b)) := by
  have ht : 0 < s+a+b := by positivity
  field_simp
  ring

end BOC.Shapes

#print axioms BOC.Shapes.marks
#print axioms BOC.Shapes.mirror
#print axioms BOC.Shapes.row
#print axioms BOC.Shapes.kernel
