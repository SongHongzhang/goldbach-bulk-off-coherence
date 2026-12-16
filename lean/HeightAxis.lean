import Mathlib

namespace BOC.HeightAxis
open Finset

variable {M : Type*} [Monoid M]

theorem adjointPower (r d : M) (hr : r*r=1) (j : ℕ) :
    (d*r)^j = r*(r*d)^j*r := by
  induction j with
  | zero => simp [hr]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]

theorem splitAxis (u v c k : ℝ) :
    let x : ℂ := u+Complex.I*v;
    let t : ℂ := c+Complex.I*k;
    -Complex.I*(x-(star t-star x)) = (k:ℂ)-Complex.I*(2*u-c) := by
  apply Complex.ext <;> simp
  ring

theorem centered {ι : Type*} [Fintype ι] (x : ι → ℤ) (b c : ℤ)
    (hs : ∑ i, x i = b*c) (hb : (Fintype.card ι : ℤ) = 2*b) :
    ∑ i, (2*x i-c) = 0 := by
  simp only [sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ, nsmul_eq_mul, hb]
  ring

theorem divisible (b c u v : ℤ) :
    (2*b) ∣ (2*(c-b*u)-c)-(2*(c-b*v)-c) := by
  exact ⟨v-u, by ring⟩

theorem bound (p t q : ℝ) (hp : p ≤ 22/7)
    (ht : 1-t ≤ 4*p/1000+8/10000+1/100000)
    (hq : q ≤ 1+1/100000) :
    1-2*t+q < 27/1000 := by linarith

theorem coarse (t q : ℝ) (ht : 5/8 < t) (hq : q ≤ 1+1/16) :
    1-2*t+q < 7/8 := by linarith

theorem normSplit (n k u : ℝ) :
    n^2-2*n*k+(k^2+u)=(n-k)^2+u := by ring

theorem shortfall (B N g : ℝ) (hb : 160 ≤ B) (hn : 0 < N)
    (hg : |g| ≤ 2*N) : g^2 < 27/1000 * B * N^2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg g) hg 2
  rw [sq_abs] at h1
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg N), sq_pos_of_pos hn]

theorem shear (n k w : ℂ) :
    n+k+w = 2*n-(n-k-w) := by ring

theorem gram (a B W : ℤ) :
    B*(B*a^2+W)-(B*a)^2=B*W := by ring

#print axioms adjointPower
#print axioms splitAxis
#print axioms centered
#print axioms divisible
#print axioms bound
#print axioms coarse
#print axioms normSplit
#print axioms shortfall
#print axioms shear
#print axioms gram

end BOC.HeightAxis
