import Mathlib
namespace BOC.HeightPratincole
open Finset

theorem triangle {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → ℝ) :
    2*(∑ p ∈ s, ∑ q ∈ s, if p < q then f p*f q else 0) =
      (∑ p ∈ s, f p)^2 - ∑ p ∈ s, f p^2 := by
  let g (p q : ι) := if p < q then f p*f q else 0
  have eq : ∀ p q, f p*f q = g p q + g q p + (if p = q then f p^2 else 0) := by
    intro p q
    rcases lt_trichotomy p q with h|h|h
    · simp [g,h,h.ne,not_lt.mpr h.le]
    · subst q; simp [g,pow_two]
    · simp [g,h,h.ne',not_lt.mpr h.le,mul_comm]
  have rev : ∑ p ∈ s, ∑ q ∈ s, g q p = ∑ p ∈ s, ∑ q ∈ s, g p q := sum_comm
  change 2 * (∑ p ∈ s, ∑ q ∈ s, g p q) = _
  rw [pow_two, sum_mul]
  simp only [mul_sum, eq, sum_add_distrib, sum_ite_eq]
  rw [rev]
  simp [two_mul, sum_add_distrib]

theorem sameForm (u v : ℝ) (hu : u = 1 ∨ u = 2) (hv : v = 1 ∨ v = 2) :
    u*v = 1 ∨ u*v = 2 ∨ u*v = 4 := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num

theorem pullback {n m s P D : ℕ} (hn : D ∣ n) (hs : P*D ∣ s) (h : m+s=n) :
    D ∣ m ∧ m ≡ n [MOD P*D] := by
  subst n
  have hd := dvd_trans (dvd_mul_left D P) hs
  have hu := Nat.modEq_zero_iff_dvd.mpr hs
  exact ⟨(Nat.dvd_add_iff_left hd).mpr hn, by simpa using (hu.add_left m).symm⟩

theorem divisorCost (u v T : ℝ) (h : u ≤ v*T) (g : 0 ≤ v) (kv : v ≤ T) :
    u ≤ T^2 := by nlinarith

theorem length (n m s b : ℝ) (hn : 0 < n) (h : m+s=n) :
    b-m/n*b=s/n*b := by field_simp; rw [← h]; ring

theorem signal (x y h a : ℝ) (hu : |x-y| ≤ a) (hy : y = h^2) : -a ≤ x := by
  nlinarith [(abs_le.mp hu).1]

theorem lowerSum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (b : ℝ) (h : ∀ i ∈ s, b ≤ f i) : s.card*b ≤ ∑ i ∈ s, f i := by
  simpa using sum_le_sum h

theorem signedEdge (x y a b : ℝ) (ha : a^2=1) (hb : b^2=1) :
    ((x-y)*a*b)^2=(x-y)^2 := by rw [mul_pow,mul_pow,ha,hb]; ring

#print axioms triangle
#print axioms sameForm
#print axioms pullback
#print axioms divisorCost
#print axioms length
#print axioms signal
#print axioms lowerSum
#print axioms signedEdge
end BOC.HeightPratincole
