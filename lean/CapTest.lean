import Mathlib

noncomputable section
namespace BOC.CapTest
open Finset

theorem localMean {p : ℝ} (hp : 1 < p) :
    (-(1/(p-1)) - 1/(p-1) + (p-2)/(p-1)^2)/p = -(1/(p-1)^2) := by
  have h : p - 1 ≠ 0 := by linarith
  have h' : p ≠ 0 := by linarith
  field_simp
  ring

theorem pair {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    M^2 - a*b ≤ M*((M-a)+(M-b)) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem test {ι : Type*} (s t : Finset ι) (f : ι → ι) (w b : ι → ℝ) (M : ℝ)
    (ht : t ⊆ s) (hm : 0 ≤ M)
    (hb : ∀ i ∈ s, b i ≤ M)
    (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ t, w i = 1)
    (hf : ∀ i ∈ t, f i ∈ t) (hi : ∀ i ∈ t, f (f i) = i) :
    (∑ i ∈ t, (M^2-b i*b (f i))) ≤ 2*M*∑ i ∈ s, (M-b i)*w i := by
  have perm : (∑ i ∈ t, (M-b (f i))) = ∑ i ∈ t, (M-b i) := by
    refine sum_bij (fun i _ => f i) hf ?_ ?_ (fun _ _ => rfl)
    · intro i ii j jj hh
      simpa [hi i ii, hi j jj] using congrArg f hh
    · exact fun j hj => ⟨f j, hf j hj, hi j hj⟩
  have bound : (∑ i ∈ t, (M-b i)) ≤ ∑ i ∈ s, (M-b i)*w i := by
    calc
      _ = ∑ i ∈ t, (M-b i)*w i := sum_congr rfl fun i ii => by rw [he i ii, mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht fun i ii _ =>
        mul_nonneg (sub_nonneg.mpr (hb i ii)) (hw i ii)
  calc
    _ ≤ ∑ i ∈ t, M*((M-b i)+(M-b (f i))) :=
      sum_le_sum fun i ii => pair (hb i (ht ii)) (hb (f i) (ht (hf i ii)))
    _ = 2*M*∑ i ∈ t, (M-b i) := by
      rw [← mul_sum, sum_add_distrib, perm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)

theorem direction {F G T U E : ℝ} (h : T-F ≤ E) (h' : U ≤ G) :
    T-G ≤ F-U+E := by linarith

theorem productTest {a b c M : ℝ} (hb : 0 ≤ b) (hm : b ≤ M) :
    a-b ≤ (a-b*c)+M*max (c-1) 0 := by
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (c-1) 0) hb,
    mul_le_mul_of_nonneg_right hm (le_max_right (c-1) 0)]

end BOC.CapTest
#print axioms BOC.CapTest.localMean
#print axioms BOC.CapTest.pair
#print axioms BOC.CapTest.test
#print axioms BOC.CapTest.direction
#print axioms BOC.CapTest.productTest
