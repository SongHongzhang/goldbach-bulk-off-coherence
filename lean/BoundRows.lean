import Mathlib

namespace BOC.BoundRows
open Finset

theorem shared {f a b : ℕ} (ha : f ∣ 2*a) (hb : f ∣ 2*b)
    (hne : b < a) : f ≤ 2*(a-b) := by
  apply Nat.le_of_dvd (by omega)
  rw [Nat.mul_sub]
  exact Nat.dvd_sub ha hb

theorem carriers {ι : Type*} (s : Finset ι) (f m : ι → ℕ)
    (a : ℕ) (ha : a ≠ 0) (h : ∀ j ∈ s, f j ∣ a) (hm : ∀ j ∈ s, m j ≤ f j) :
    ∑ j ∈ s, m j ≤ a*s.card := by
  calc
    _ ≤ ∑ _j ∈ s, a := sum_le_sum fun j hj =>
      (hm j hj).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) (h j hj))
    _ = _ := by simp [Nat.mul_comm]

theorem moment {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (r : ℕ) {t : ℝ} (ht : 0 < t) (ha : ∀ j ∈ s, 0 ≤ a j) :
    ((s.filter (fun j => t ≤ a j)).card : ℝ) * t^r ≤ ∑ j ∈ s, (a j)^r := by
  let u := s.filter (fun j => t ≤ a j)
  calc
    _ = ∑ _j ∈ u, t^r := by simp [u]
    _ ≤ ∑ j ∈ u, (a j)^r := sum_le_sum fun j hj =>
      pow_le_pow_left₀ ht.le (mem_filter.mp hj).2 r
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ =>
      pow_nonneg (ha j hj) r

theorem band {L u t : ℝ} (hu : |u| ≤ L) (ht : 2*L ≤ |t|) :
    L ≤ |t-u| := by
  linarith [show |t| ≤ |t-u|+|u| by simpa using abs_add_le (t-u) u]

theorem density {L h H d : ℝ} (hd : |d-H| ≤ L*h) (hx : L*h ≤ H/2) :
    H/2 ≤ d ∧ d ≤ 3*H/2 := by
  rw [abs_le] at hd
  constructor <;> linarith

theorem threshold {L H : ℝ} (hH : 0 < H) (hl : 0 ≤ L)
    (hs : L ≤ Real.sqrt H) : L^2/H ≤ L/Real.sqrt H := by
  apply (div_le_div_iff₀ hH (Real.sqrt_pos.2 hH)).mpr
  calc
    _ ≤ L*Real.sqrt H*Real.sqrt H := by
      rw [pow_two]
      gcongr
    _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt hH.le]

theorem variance {p a b c : ℝ} (hp : 0 < p)
    (hv : c ≤ a-b^2/p) :
    c/p ≤ a/p-(b/p)^2 := by
  have h := (div_le_div_of_nonneg_right hv hp.le)
  convert h using 1
  field_simp

theorem restore {p a b d : ℝ} (hp : 0 < p) :
    b + p*((a-b+d)/p)=a+d := by
  rw [mul_div_cancel₀ _ hp.ne']
  ring

end BOC.BoundRows

#print axioms BOC.BoundRows.shared
#print axioms BOC.BoundRows.carriers
#print axioms BOC.BoundRows.moment
#print axioms BOC.BoundRows.band
#print axioms BOC.BoundRows.density
#print axioms BOC.BoundRows.threshold
#print axioms BOC.BoundRows.variance
#print axioms BOC.BoundRows.restore
