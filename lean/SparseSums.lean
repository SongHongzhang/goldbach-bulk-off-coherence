import Mathlib

namespace BOC.SparseSums

open Finset

theorem singleton {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b : ℝ)
    (hf : ∑ i ∈ s, f i = 0) : ∑ i ∈ s, f i*b = 0 := by
  rw [← sum_mul, hf, zero_mul]

theorem fewSymbols {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (f : ι → κ)
    (m : ℕ) (hs : s.card = 2*m)
    (h : ∀ k ∈ s.image f, 2 ≤ (s.filter (fun i => f i = k)).card) :
    (s.image f).card ≤ m := by
  have he : (∑ k ∈ s.image f, (s.filter (fun i => f i = k)).card) = s.card := by
    simp only [card_filter]
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl ?_) (show ∑ _i ∈ s, (1:ℕ) = s.card by simp)
    intro i hi
    simp [mem_image_of_mem f hi]
  have hh := sum_le_sum h
  rw [he, hs, sum_const, smul_eq_mul] at hh
  omega

theorem maximum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (i : ι) (hi : i ∈ s)
    (m : ℕ) : |f i|^(2*m) ≤ ∑ j ∈ s, |f j|^(2*m) := by
  exact single_le_sum (f := fun j => |f j|^(2*m))
    (fun j _ => by positivity) hi

theorem compress (L M H q n : ℝ) :
    M * (q*H^2/n^2 * L) = (M*q/n)*(H^2/n*L) := by
  ring

theorem error (x y t σ c d : ℝ) (hs : |σ| = 1)
    (hc : |x-y| ≤ c) (hd : t ≤ d) :
    σ*x + t ≤ σ*y + c + d := by
  have hh : σ*(x-y) ≤ c := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, hs, one_mul]
    exact hc
  linarith

theorem power (W m S : ℝ) (k : ℕ) :
    (W^2*m^2*S)^k = W^(2*k)*m^(2*k)*S^k := by
  simp only [mul_pow, pow_mul]

end BOC.SparseSums
#print axioms BOC.SparseSums.singleton
#print axioms BOC.SparseSums.fewSymbols
#print axioms BOC.SparseSums.maximum
#print axioms BOC.SparseSums.compress
#print axioms BOC.SparseSums.error
#print axioms BOC.SparseSums.power
