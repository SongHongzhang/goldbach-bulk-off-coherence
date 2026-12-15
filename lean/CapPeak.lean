import Mathlib

noncomputable section
namespace BOC.CapPeak
open Finset

theorem missing {k : ℕ} :
    (if k = 0 then (1 : ℝ) else 0) ≤ 1 - k + (k : ℝ)*(k-1)/2 := by
  by_cases h : k = 0
  · simp [h]
  simp only [h, ↓reduceIte]
  by_cases h1 : k = 1
  · simp [h1]
  have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  nlinarith

theorem trim {x u : ℝ} (hx : x ≤ 7/10) (hu : x ≤ u) (hv : u ≤ x+1/2) :
    1-u+u^2/2 ≤ 1-x+x^2/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2-u-x by linarith)]

theorem fill {p r e : ℝ} (hr : (1-e)*p ≤ r) (hl : r ≤ p) :
    0 ≤ p-r ∧ p-r ≤ e*p ∧ r+(p-r) = p := by
  constructor
  · linarith
  exact ⟨by nlinarith, by ring⟩

theorem marginal {a b c d : ℝ} (h : a+b = c) :
    a*d+b*d = c*d := by rw [← add_mul, h]

theorem hitMass {ι : Type*} (s : Finset ι) (f : ι → ι) (e : ι → ℝ) (M z : ℝ)
    (hf : ∀ i ∈ s, f i ∈ s) (hi : ∀ i ∈ s, f (f i) = i)
    (he : ∀ i ∈ s, 0 ≤ e i) (hz : ∀ i ∈ s, e i ≤ z*M) :
    let D := ∑ i ∈ s, (M^2-(M-e i)*(M-e (f i)))
    (2-z)*M*(∑ i ∈ s, e i) ≤ D ∧ D ≤ 2*M*(∑ i ∈ s, e i) := by
  have perm : (∑ i ∈ s, e (f i)) = ∑ i ∈ s, e i := by
    refine sum_bij (fun i _ => f i) hf ?_ ?_ (fun _ _ => rfl)
    · intro i ii j jj hh
      simpa [hi i ii, hi j jj] using congrArg f hh
    · exact fun j hj => ⟨f j, hf j hj, hi j hj⟩
  have h : (∑ i ∈ s, (M^2-(M-e i)*(M-e (f i)))) =
      2*M*(∑ i ∈ s, e i) - ∑ i ∈ s, e i*e (f i) := by
    calc
      _ = ∑ i ∈ s, (M*e i+M*e (f i)-e i*e (f i)) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, perm]; ring
  have hq : (∑ i ∈ s, e i*e (f i)) ≤ z*M*(∑ i ∈ s, e i) := by
    rw [mul_sum]
    exact sum_le_sum fun i ii => by
      rw [mul_comm (e i)]
      exact mul_le_mul_of_nonneg_right (hz (f i) (hf i ii)) (he i ii)
  have hp : 0 ≤ ∑ i ∈ s, e i*e (f i) :=
    sum_nonneg fun i ii => mul_nonneg (he i ii) (he (f i) (hf i ii))
  dsimp only
  constructor <;> linarith

end BOC.CapPeak
#print axioms BOC.CapPeak.missing
#print axioms BOC.CapPeak.trim
#print axioms BOC.CapPeak.fill
#print axioms BOC.CapPeak.marginal
#print axioms BOC.CapPeak.hitMass
