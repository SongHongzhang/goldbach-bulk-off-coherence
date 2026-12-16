import Mathlib

namespace BOC.HeightSora

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cross (a b : ι → ℝ) (M : ι → ι → ℝ) (r : ℝ)
    (h : ∀ i j, M i j = if i=j then r else 0) :
    (∑ i, ∑ j, a i*b j*M i j) = r * ∑ i, a i*b i := by
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
theorem noiseProduct (S : Finset ι) (r : ℝ) :
    (∏ _i ∈ S, r) = r^S.card := Finset.prod_const r

theorem noiseEnergy (u v z : ℝ) :
    z*(((u-v)/2)^2-((u+v)/2)^2) = -(z*u*v) := by ring

theorem energyCost (u v : ℝ) : |((u-v)/2)^2-((u+v)/2)^2| ≤
    ((u-v)/2)^2+((u+v)/2)^2 := by
  rw [abs_le]
  constructor <;> linarith [sq_nonneg ((u-v)/2), sq_nonneg ((u+v)/2)]

theorem chebStep (x y z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ z)
    (w : ℝ) (hw : |w| ≤ z) : |2*x*y-w| ≤ 3*z := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul hx hy (abs_nonneg _) (by norm_num)]

theorem scaleCost (k : ℕ) :
    (4:ℝ)^k*(3/4)^(8*k) ≤ (1/2:ℝ)^k := by
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

omit [DecidableEq ι] in
theorem lowDegree (a : ι → ℝ) (d : ι → ℕ) (k : ℕ) (hd : ∀ i, d i ≤ k) :
    (∑ i, |a i|) ≤ (4:ℝ)^k * ∑ i, |a i|/(4:ℝ)^(d i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (hd i)) (abs_nonneg _)).trans_eq
    (mul_comm _ _)

theorem signedTail (x y a b c : ℝ) (h : |x-y| ≤ c) (k : |a-b| ≤ c) :
    |(x-a)-(y-b)| ≤ 2*c := by
  rw [show x-a-(y-b)=x-y-(a-b) by ring]
  exact (abs_sub _ _).trans (by linarith)

theorem cubeControl (x y : ℝ) : |x-y|^3 ≤ 4*|x^3-y^3| := by
  rw [← abs_pow, show x^3-y^3=(x-y)*(x^2+x*y+y^2) by ring, abs_mul]
  have h : 0 ≤ x^2+x*y+y^2 := by nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  rw [abs_of_nonneg h, show (x-y)^3=(x-y)*(x-y)^2 by ring, abs_mul,
    abs_of_nonneg (sq_nonneg (x-y))]
  linarith [mul_le_mul_of_nonneg_left (sq_nonneg (x+y)) (abs_nonneg (x-y))]

#print axioms cross
#print axioms noiseProduct
#print axioms noiseEnergy
#print axioms energyCost
#print axioms chebStep
#print axioms scaleCost
#print axioms lowDegree
#print axioms signedTail
#print axioms cubeControl

end BOC.HeightSora
