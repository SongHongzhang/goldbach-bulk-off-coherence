import Mathlib

namespace BOC.HeightBlueMagpie

theorem differences (x y z n s d : ℤ) (hy : x+y = n) (hz : z = y+s)
    (hx : d ∣ x) (hd : d ∣ z) : d ∣ n+s := by
  rw [← hy, add_assoc, ← hz]
  exact dvd_add hx hd

theorem steps (y z s d : ℤ) (hz : z = y+s) (hy : d ∣ y) (hd : d ∣ z) :
    d ∣ s := (dvd_add_right hy).mp (hz ▸ hd : d ∣ y+s)

theorem sumSq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, |f i|)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i^2 := by
  simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => |f i|)

theorem vanishing (M Q S E : ℝ) (hq : 0 < Q) (h : M * Q ≤ S * Q * E) :
    M ≤ S * E := by
  apply le_of_mul_le_mul_right _ hq
  linarith

theorem columnRank {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin 13) (Fin m) K) (h : A.rank = 13) : 13 ≤ m := by
  simpa [h] using A.rank_le_card_width

theorem product (x y : ℤ) : (1-x)*(1-y) = 1-x-y+x*y := by ring

theorem budget (B err d : ℝ) (hb : 0 < B) (he : err ≤ B)
    (hd : d ≤ B) : 10*B+d < 13*B-err := by linarith

#print axioms differences
#print axioms steps
#print axioms sumSq
#print axioms vanishing
#print axioms columnRank
#print axioms product
#print axioms budget

end BOC.HeightBlueMagpie
