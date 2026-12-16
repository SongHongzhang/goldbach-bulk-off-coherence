import Mathlib

namespace BOC.AxisStar

open Finset

theorem level {ι : Type*} (s : Finset ι) (n : ι → ℕ) (v : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, n i * v i ≤ B) :
    ∑ i ∈ s, n i * v i ≤ s.card * B := by
  calc
    _ ≤ ∑ _ ∈ s, B := sum_le_sum h
    _ = _ := by simp

theorem balanced {ι : Type*} [Fintype ι] (f : ι → ℝ) (N d r D : ℝ)
    (h : ∀ i, f i ≤ N*(r-d)) (e : ∑ i, f i = Fintype.card ι * r * D)
    (hne : Nonempty ι) :
    r*D ≤ N*(r-d) := by
  have a : (0:ℝ) < Fintype.card ι := by positivity
  apply le_of_mul_le_mul_left _ a
  rw [← mul_assoc, ← e]
  simpa using (sum_le_sum (s := univ) (fun i _ => h i))

theorem dimension (B D N r d : ℝ) (h : 0 < B)
    (e : B*D*r ≤ B*N*(r-d)) :
    N*d ≤ r*(N-D) := by
  have g := le_of_mul_le_mul_left
    (show B*(D*r) ≤ B*(N*(r-d)) by linarith) h
  linarith

theorem product (n k l x y z : ℝ) (hn : 0 < n)
    (h : k*x + l*y ≤ n*z) :
    k/n*x + l/n*y ≤ z := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  apply (div_le_iff₀ hn).mpr
  linarith

theorem dual (h f u a b : ℝ) (hx : h-u ≤ a) (hy : f+u ≤ b) :
    h+f ≤ a+b := by linarith

theorem matchTilt (h f u a b : ℝ) (hx : h-u = a) (hy : f+u = b) :
    h+f = a+b := by linarith

theorem tangent (x y u d t : ℝ) (ht : 0 < t)
    (h : t*(y-x) + d ≤ 0) (e : t*u ≤ d) : y+u ≤ x := by
  have g : t*(y+u-x) ≤ 0 := by linarith
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right g ht)

theorem normal {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h : ∀ i ∈ s, 0 < p i) (e : ∑ i ∈ s, p i = 1)
    (a : ℝ) (ha : 0 < a) :
    a * Real.log (∑ i ∈ s, Real.exp (-(-a*Real.log (p i))/a)) = 0 := by
  have g : ∀ i ∈ s, Real.exp (-(-a*Real.log (p i))/a) = p i := by
    intro i hi
    rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ ha.ne', Real.exp_log (h i hi)]
  rw [sum_congr rfl g, e, Real.log_one, mul_zero]

theorem gibbs {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (ep : ∑ i ∈ s, p i = 1) (eq : ∑ i ∈ s, q i ≤ 1) :
    ∑ i ∈ s, p i * (Real.log (q i) - Real.log (p i)) ≤ 0 := by
  calc
    _ ≤ ∑ i ∈ s, (q i - p i) := by
      apply sum_le_sum
      intro i hi
      have a := hp i hi
      have b := hq i hi
      rw [← Real.log_div b.ne' a.ne']
      have g := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos b a)) a.le
      rwa [mul_sub, mul_div_cancel₀ _ a.ne', mul_one] at g
    _ ≤ 0 := by rw [sum_sub_distrib, ep]; linarith

end BOC.AxisStar

#print axioms BOC.AxisStar.level
#print axioms BOC.AxisStar.balanced
#print axioms BOC.AxisStar.dimension
#print axioms BOC.AxisStar.product
#print axioms BOC.AxisStar.dual
#print axioms BOC.AxisStar.matchTilt
#print axioms BOC.AxisStar.tangent
#print axioms BOC.AxisStar.normal
#print axioms BOC.AxisStar.gibbs
