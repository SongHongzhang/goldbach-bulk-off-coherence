import Mathlib

namespace BOC.HeightHobby
open Finset

theorem moment (s : Finset ℕ) (D R : ℝ) (p q t : ℕ → ℝ)
    (h : (∑ i ∈ s, q i) = R + ∑ i ∈ s, p i)
    (k : ∑ i ∈ s, t i*p i = ∑ i ∈ s, t i*q i) :
    ∑ i ∈ s, ((2*D-t i)*p i+(t i-D)*q i) =
    D*((∑ i ∈ s, (p i+q i))-3*R)/2 := by
  simp only [sub_mul, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [h, k]
  ring

theorem minCost (D R C S : ℝ) (hd : 0 < D) (hs : 0 ≤ S)
    (e : S = D*(C-3*R)/2) : 3*R ≤ C := by
  by_contra! h
  nlinarith

theorem shortPath (D w L a b g : ℝ)
    (h : 0 < D) (ha : D ≤ a) (hb : a ≤ D+w)
    (hc : D ≤ b) (hd : b ≤ D+w)
    (he : 2*w ≤ g) (hf : g ≤ L) (hi : 100*L ≤ D) :
    2*D-L ≤ a+b-g ∧ a+b-g ≤ 2*D ∧ D < a+b-g := by
  constructor
  · linarith
  constructor <;> linarith

theorem shortSum (u v : ℕ → ℝ) (p z y r q : ℕ) :
    (u p+v q) - (u p+v r) + (u y+v r) - (u y+v z) =
    v q-v z := by ring

theorem shiftIndex (N k i : ℕ) (hg : i+k < N) :
    (i+k)%N = i+k := Nat.mod_eq_of_lt hg

theorem wrapCount (N k : ℕ) :
    ((range N).filter (fun i => N ≤ i+k)).card ≤ k := by
  have h : (range N).filter (fun i => N ≤ i+k) ⊆ Ico (N-k) N := by
    intro i hi
    simp only [mem_filter, mem_range, mem_Ico] at hi ⊢
    omega
  refine (card_le_card h).trans ?_
  rw [Nat.card_Ico]
  omega

theorem savings (R E : ℝ) :
    3*(R-E)+5*E=3*R+2*E := by ring

theorem edgeMass (D x y a b : ℝ) (h : 0 ≤ a) (k : 0 ≤ b)
    (h1 : D ≤ x) (h2 : y ≤ 2*D) :
    0 ≤ (2*D-y)*a+(x-D)*b := by
  exact add_nonneg (mul_nonneg (by linarith) h) (mul_nonneg (by linarith) k)

theorem rigidity (u v e P N R a b : ℝ)
    (hp : |u-P*a| ≤ e) (hn : |v-N*b| ≤ e)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : N=P+R) (k : R ≤ P) :
    |u-v-R*(a-2*b)| ≤ 2*e+2*(P-R) := by
  have ha' := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (sub_nonneg.mpr k)
  have ha'' := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 (sub_nonneg.mpr k)
  have hb' := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (sub_nonneg.mpr k)
  have hb'' := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (sub_nonneg.mpr k)
  subst N
  rw [abs_le] at hp hn ⊢
  constructor <;> linarith

#print axioms moment
#print axioms minCost
#print axioms shortPath
#print axioms shortSum
#print axioms shiftIndex
#print axioms wrapCount
#print axioms savings
#print axioms edgeMass
#print axioms rigidity

end BOC.HeightHobby
