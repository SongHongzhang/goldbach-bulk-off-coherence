import Mathlib

namespace BOC.BitPrime

theorem peel {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ι → ℝ) (x : ι → ℝ) (hx : ∀ i, x i ^ 2 = 1) :
    (∑ i ∈ s, ∑ j ∈ s, x i*x j*a i j) - (∑ i ∈ s, a i i) =
    ∑ i ∈ s, ∑ j ∈ s.erase i, x i*x j*a i j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase s (fun j => x i*x j*a i j) hi, ← sq, hx, one_mul]
  abel

theorem signs {ι : Type*} (s : Finset ι) (a x : ι → ℝ) (hx : ∀ i, |x i| = 1) :
    |∑ i ∈ s, x i*a i| ≤ ∑ i ∈ s, |a i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, hx]

theorem force {s d e : ℤ} (hd : d ≠ 0) (a b : ℤ)
    (h : s+d*a = e) (k : s+d*b = e) : a=b := by
  apply mul_left_cancel₀ hd
  linarith

theorem exceptional {ι : Type*} (s : Finset ι) (f : ι → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (h : ∀ i ∈ s, t ≤ |f i|) :
    (s.card:ℝ) * t^2 ≤ ∑ i ∈ s, f i ^ 2 := by
  have a := Finset.sum_le_sum (s := s) (fun i hi => pow_le_pow_left₀ ht (h i hi) 2)
  simpa using a

theorem factor {q d m k j : ℤ} (h : q ∣ m+d*k)
    (g : q ∣ m+d*j) : q ∣ d*(k-j) := by
  rw [show d*(k-j) = (m+d*k)-(m+d*j) by ring]
  exact dvd_sub h g

theorem transfer {z w e t : ℝ} (h : |z-w| ≤ e) (k : -t+e ≤ z) :
    -t ≤ w := by linarith [(abs_le.mp h).2]

#print axioms peel
#print axioms signs
#print axioms force
#print axioms exceptional
#print axioms factor
#print axioms transfer
end BOC.BitPrime
