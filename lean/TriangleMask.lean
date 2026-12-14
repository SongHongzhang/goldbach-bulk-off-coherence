import Mathlib

noncomputable section
namespace BOC.TriangleMask
open Finset

theorem triangle {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (x-y)^2+(y-z)^2+(z-x)^2 ≤ 2 := by
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  obtain ⟨hz0,hz1⟩ := hz
  nlinarith [mul_nonneg (mul_nonneg hx0 hy0) hz0,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1))
      (sub_nonneg.mpr hz1)]

theorem chain (f : ℕ → ℝ) (L : ℕ) {B : ℝ}
    (h : ∀ i ∈ range L, 2*f i + f (i+1) ≤ B) :
    3 * ∑ i ∈ range L, f i ≤ L*B+f 0-f L := by
  have ht := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range] at ht
  have he := sum_range_succ' f L
  rw [sum_range_succ] at he
  linarith

theorem reflect {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (f : ι → ℝ) :
    |∑ i, f i * f (e i)| ≤ ∑ i, f i ^ 2 := by
  have hu := Equiv.sum_comp e (fun i => f i ^ 2)
  rw [abs_le]
  constructor
  · have h := sum_nonneg (s := (univ : Finset ι))
      (fun i _ => sq_nonneg (f i + f (e i)))
    simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum] at h
    linarith
  · have h := sum_nonneg (s := (univ : Finset ι))
      (fun i _ => sq_nonneg (f i - f (e i)))
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at h
    linarith

theorem solve {d k : ℝ} (hd : 0 ≤ d) (hk : 0 < k) (t : ℝ) :
    let c := (t + Real.sqrt (t^2 + k*d)) / k
    0 ≤ c ∧ k*c^2-2*t*c = d := by
  dsimp only
  have h := Real.sq_sqrt (show 0 ≤ t^2+k*d by positivity)
  constructor
  · apply div_nonneg _ hk.le
    have hn := Real.sqrt_nonneg (t^2+k*d)
    nlinarith [mul_nonneg hk.le hd]
  · field_simp
    nlinarith

theorem unitColor (j : ℕ) : (2:ℕ)^j % 3 ≠ 0 := by
  intro h
  have hp : Nat.Prime 3 := by decide
  have := hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h : 3 ∣ (2:ℕ)^j)
  exact (by decide : ¬ 3 ∣ (2:ℕ)) this

theorem flip (u v : ℝ) :
    (u-v)*((1-u)-(1-v)) = -(u-v)^2 := by ring

end BOC.TriangleMask
#print axioms BOC.TriangleMask.triangle
#print axioms BOC.TriangleMask.chain
#print axioms BOC.TriangleMask.reflect
#print axioms BOC.TriangleMask.solve
#print axioms BOC.TriangleMask.unitColor
#print axioms BOC.TriangleMask.flip
