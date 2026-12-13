import Mathlib

noncomputable section
namespace BOC.Cube
open Finset

def atom (p : ℝ) (b : Bool) : ℝ := if b then 1 / p else 1 - 1 / p
def psi (p : ℝ) (b : Bool) : ℝ := if b then -1 else 1 / (p - 1)
def bit (p : ℝ) (u b : Bool) : ℝ := if u then psi p b else 1

theorem local_pair (p : ℝ) (hp : 1 < p) (u v : Bool) :
    (∑ b : Bool, atom p b * bit p u b * bit p v b) =
    if u = v then (if u then 1 / (p - 1) else 1) else 0 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  cases u <;> cases v <;> simp [atom, bit, psi] <;>
    field_simp <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def prob (p : ι → ℝ) (x : ι → Bool) : ℝ := ∏ i, atom (p i) (x i)
def wave (p : ι → ℝ) (a : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i, bit (p i) (decide (i ∈ a)) (x i)
def norm (p : ι → ℝ) (a : Finset ι) : ℝ := ∏ i ∈ a, 1 / (p i - 1)

theorem pair (p : ι → ℝ) (hp : ∀ i, 1 < p i) (a b : Finset ι) :
    (∑ x, prob p x * wave p a x * wave p b x) =
    if a = b then norm p a else 0 := by
  let f : ι → Bool → ℝ := fun i e =>
    atom (p i) e * bit (p i) (decide (i ∈ a)) e * bit (p i) (decide (i ∈ b)) e
  have h : (∑ x, prob p x * wave p a x * wave p b x) = ∏ i, ∑ e, f i e := by
    rw [Fintype.prod_sum]
    simp only [prob, wave, f, prod_mul_distrib]
  rw [h]
  by_cases hab : a = b
  · subst b
    conv_lhs =>
      arg 2
      ext i
      unfold f
      rw [local_pair (p i) (hp i)]
    simp only [ite_true, decide_eq_true_eq, prod_ite_mem, univ_inter, norm]
  · rw [ite_eq_right hab]
    have hn : ∃ i, ¬ (i ∈ a ↔ i ∈ b) := by
      by_contra! he
      exact hab (Finset.ext he)
    obtain ⟨i, hi⟩ := hn
    apply prod_eq_zero (mem_univ i)
    unfold f
    rw [local_pair (p i) (hp i)]
    simp [hi]

def poly (p : ι → ℝ) (c : Finset ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ a, c a * wave p a x

theorem diagonal (p : ι → ℝ) (hp : ∀ i, 1 < p i) (c : Finset ι → ℝ) :
    (∑ x, prob p x * (poly p c x)^2) = ∑ a, c a ^ 2 * norm p a := by
  have h (x : ι → Bool) : prob p x * (poly p c x)^2 =
      ∑ a, ∑ b, (c a * c b) * (prob p x * wave p a x * wave p b x) := by
    unfold poly
    rw [pow_two, sum_mul]
    simp_rw [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, pair p hp, mul_ite, mul_zero]
  simp [pow_two]

theorem shell (p : ι → ℝ) (hp : ∀ i, 1 < p i)
    (d : Finset ι → ℕ) (q R : ℕ) (hq : 0 < q) :
    (∑ x, prob p x *
      (poly p (fun a => if d a ≤ R then 1 else 0) x -
       poly p (fun a => if q * d a ≤ R then 1 else 0) x)^2) =
    ∑ a : Finset ι with d a ≤ R ∧ R < q * d a, norm p a := by
  let c := fun a => (if d a ≤ R then (1:ℝ) else 0) -
    (if q * d a ≤ R then 1 else 0)
  have he (x : ι → Bool) :
      poly p (fun a => if d a ≤ R then 1 else 0) x -
      poly p (fun a => if q * d a ≤ R then 1 else 0) x = poly p c x := by
    simp only [poly, c, sub_mul, sum_sub_distrib]
  simp_rw [he]
  rw [diagonal p hp, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : q * d a ≤ R
  · have hd : d a ≤ R := (Nat.le_mul_of_pos_left _ hq).trans h
    simp [c, h, hd, not_lt_of_ge h]
  · by_cases hd : d a ≤ R <;> simp [c, hd, h, lt_of_not_ge h]

end BOC.Cube
#print axioms BOC.Cube.local_pair
#print axioms BOC.Cube.pair
#print axioms BOC.Cube.diagonal
#print axioms BOC.Cube.shell
