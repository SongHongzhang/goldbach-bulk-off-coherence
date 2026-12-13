import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace BOC.Collapse

theorem zeroMoment {n : ℕ} (h : 1 < n) :
    ∑ a ∈ n.divisors, (μ a : ℝ) = 0 := by
  rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
  simp [h.ne']

/-- The quadratic kernel has just one nonzero mixed term. -/
theorem mixed {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (T : ℝ) :
    (∑ a ∈ x.divisors, ∑ b ∈ y.divisors,
      (μ a : ℝ) * μ b * (T - log a - log b)^2 / 2) = Λ x * Λ y := by
  have split (a b : ℕ) :
      (μ a : ℝ) * μ b * (T - log a - log b)^2 / 2 =
        ((μ a : ℝ) * (T - log a)^2 / 2) * μ b +
        (μ a : ℝ) * ((μ b : ℝ) * (log b ^ 2 / 2 - T * log b)) +
        ((μ a : ℝ) * log a) * ((μ b : ℝ) * log b) := by ring
  simp_rw [split, sum_add_distrib, ← mul_sum, zeroMoment hy, mul_zero, sum_const_zero,
    zero_add, sum_moebius_mul_log_eq]
  rw [← sum_mul, ← sum_mul, zeroMoment hx, sum_moebius_mul_log_eq]
  ring

/-- Each divisor of the product splits in one way, even for prime powers. -/
theorem join {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x.Coprime y)
    (f : ℕ → ℝ) :
    (∑ a ∈ x.divisors, ∑ b ∈ y.divisors, (μ a : ℝ) * μ b * f (a*b)) =
    ∑ c ∈ (x*y).divisors, (μ c : ℝ) * f c := by
  rw [← sum_product']
  refine sum_nbij' (fun ab => ab.1 * ab.2) (fun c => (c.gcd x, c.gcd y)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hab
    simp only [mem_product, Nat.mem_divisors] at hab
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hab.1.1 hab.2.1, mul_ne_zero hx hy⟩
  · intro c _
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hx⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hy⟩⟩
  · rintro ⟨a,b⟩ hab
    simp only [mem_product, Nat.mem_divisors] at hab
    refine Prod.ext ?_ ?_
    · change (a*b).gcd x = a
      rw [mul_comm]
      exact Nat.gcd_mul_of_coprime_of_dvd (h.symm.of_dvd_left hab.2.1) hab.1.1
    · exact Nat.gcd_mul_of_coprime_of_dvd (h.of_dvd_left hab.1.1) hab.2.1
  · intro c hc
    exact (h.gcd_mul c).symm.trans (Nat.gcd_eq_left (Nat.mem_divisors.mp hc).1)
  · rintro ⟨a,b⟩ hab
    simp only [mem_product, Nat.mem_divisors] at hab
    simp only [isMultiplicative_moebius.map_mul_of_coprime
      (h.of_dvd hab.1.1 hab.2.1), Int.cast_mul]

/-- The shift can be chosen independently for each coprime pair. -/
theorem productKernel {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (h : x.Coprime y)
    (t : ℝ) :
    (∑ z ∈ (x*y).divisors, (μ (x*y/z) : ℝ) * ((log z - t)^2 / 2)) =
    Λ x * Λ y := by
  have hx' := (Nat.zero_lt_of_lt hx).ne'
  have hy' := (Nat.zero_lt_of_lt hy).ne'
  have flip := Nat.sum_divisorsAntidiagonal' (n := x*y)
    (fun c z => (μ c : ℝ) * ((log z - t)^2 / 2))
  rw [← flip, Nat.sum_divisorsAntidiagonal (fun c z => (μ c : ℝ) * ((log z - t)^2 / 2)),
    ← join hx' hy' h (fun c => (log (x*y/c) - t)^2 / 2),
    ← mixed hx hy (log (x*y) - t)]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have hd := mul_dvd_mul (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hb).1
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors ha).ne'
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hb).ne'
  have hd' : ((a*b : ℕ) : ℝ) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero ha' hb'
  simp only [log_apply, Nat.cast_div hd hd', Real.log_div
    (Nat.cast_ne_zero.mpr (mul_ne_zero hx' hy')) hd']
  rw [Nat.cast_mul (α := ℝ) a b, Real.log_mul ha' hb']
  ring

/-- Keeping only z coprime to the sum makes other pairs vanish automatically. -/
theorem automatic {x y z : ℕ} (hz : z ∣ x*y) (h : (x+y).Coprime z)
    (hc : ¬ x.Coprime y) : μ (x*y/z) = 0 := by
  obtain ⟨p,hp,hx,hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have e : p.Coprime z := h.of_dvd_left (dvd_add hx hy)
  apply moebius_eq_zero_of_not_squarefree
  intro hs
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  apply (e.mul_left e).dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' hz]
  exact mul_dvd_mul hx hy

theorem discriminant (x m z q : ℤ) (h : x * (m - x) = z * q) :
    (m - 2*x)^2 + 4*z*q = m^2 := by
  linear_combination -4 * h

end BOC.Collapse

#print axioms BOC.Collapse.zeroMoment
#print axioms BOC.Collapse.mixed
#print axioms BOC.Collapse.join
#print axioms BOC.Collapse.productKernel
#print axioms BOC.Collapse.automatic
#print axioms BOC.Collapse.discriminant
