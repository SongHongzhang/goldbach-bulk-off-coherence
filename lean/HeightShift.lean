import Mathlib

namespace BOC.HeightShift

theorem slide {G : Type*} [AddCommGroup G] (x y t : G) :
    x+t+y = x+y+t := by abel

theorem recover {G : Type*} [AddCommGroup G] (x t : G) :
    x+t-t = x := add_sub_cancel_right x t

theorem regular {G : Type*} [Fintype G] [AddCommGroup G] (X : G → ℝ) (x : G) :
    ∑ y, X (x+y) = ∑ z, X z :=
  Equiv.sum_comp (Equiv.addLeft x) X

theorem common {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (f : ι → κ → ℝ) (hf : ∀ i, 0 ≤ ∑ j, f i j) :
    ∃ j, 0 ≤ ∑ i, f i j := by
  by_contra! h
  have hneg := Finset.sum_neg (s := Finset.univ) (fun j _ => h j)
    Finset.univ_nonempty
  rw [Finset.sum_comm] at hneg
  exact (not_lt_of_ge (Finset.sum_nonneg (fun i _ => hf i))) hneg

theorem tangent (x : ℝ) (hx : -(1/2) ≤ x) :
    x - 2*x^2 ≤ Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at ht
  have hs : (1+x)⁻¹ ≤ 1-x+2*x^2 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  linarith

theorem logBound (x b : ℝ) (hb : 0 < b) (hl : -(1/2) ≤ x/b)
    (hx : 4*x^2 ≤ b) :
    (x-1/2)/b ≤ Real.log (1+x/b) := by
  apply le_trans _ (tangent _ hl)
  field_simp
  nlinarith

theorem productTest {ι : Type*} [Fintype ι] (x : ι → ℝ) (h : ∀ i, 0 < x i)
    (ht : 0 ≤ ∑ i, Real.log (x i)) : 1 ≤ ∏ i, x i := by
  rw [← Real.log_prod (fun i _ => (h i).ne')] at ht
  exact (Real.log_nonneg_iff (Finset.prod_pos (fun i _ => h i))).mp ht

theorem budget (m b k : ℝ) (hb : 0 < b) (hm : b*k ≤ m)
    (x : ℝ) (h : 0 ≤ k + m*((x+4)/b)) (hp : 0 < m) : -5 ≤ x := by
  field_simp at h
  nlinarith

theorem discard (p q r : ℝ) (hp : 1/2 ≤ p) (hq : p*q ≤ r) (hn : 0 ≤ q) :
    q ≤ 2*r := by nlinarith


#print axioms slide
#print axioms recover
#print axioms regular
#print axioms common
#print axioms tangent
#print axioms logBound
#print axioms productTest
#print axioms budget
#print axioms discard

end BOC.HeightShift
