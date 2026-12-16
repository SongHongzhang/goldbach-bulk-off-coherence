import Mathlib
namespace BOC.HeightTinamou
open Finset

theorem chord (x : ℝ) (a : 30/100 ≤ x) (b : x ≤ 39/100) :
    x/(1-x) ≤ 3/7+(x-30/100)*1000/427 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

theorem endpoint (s : ℝ) (h : 99/100 ≤ s) :
    (1-s)*(9/7+(s-9/10)*1000/427) ≤ s*((6/7+39/61)/99) := by
  nlinarith [sq_nonneg (s-99/100)]

theorem ratio (x s : ℝ) (hx : x < 1) (hs : 0 < s) :
    (1-x/s)/(1-x) = 1-(1-s)/s*(x/(1-x)) := by
  have h : 0 < 1-x := by linarith
  field_simp
  ring

theorem triple (s x y z : ℝ) (e : s=x+y+z)
    (hs : 99/100 ≤ s) (ht : s ≤ 1)
    (ax : 30/100 ≤ x) (bx : x ≤ 39/100) (ay : 30/100 ≤ y)
    (by' : y ≤ 39/100) (az : 30/100 ≤ z) (bz : z ≤ 39/100) :
    3-(6/7+39/61)/99 ≤ (1-x/s)/(1-x)+(1-y/s)/(1-y)+(1-z/s)/(1-z) := by
  have h : 0 < s := by linarith
  have m : x/(1-x)+y/(1-y)+z/(1-z) ≤ 9/7+(s-9/10)*1000/427 := by
    linarith [chord x ax bx,chord y ay by',chord z az bz]
  have l := (mul_le_mul_of_nonneg_left m (sub_nonneg.mpr ht)).trans (endpoint s hs)
  have g : (1-s)/s*(x/(1-x)+y/(1-y)+z/(1-z)) ≤ (6/7+39/61)/99 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h,mul_comm _ s]
    exact l
  rw [ratio x s (by linarith) h,ratio y s (by linarith) h,ratio z s (by linarith) h]
  linarith

theorem sharp : (9394/18717:ℝ)*(4-(6/7+39/61)/99)=2 := by norm_num

theorem lower (a b c x y z M : ℝ) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (k : 2-(a*x+b*y+c*z) ≤ M) :
    2 ≤ M*(1+x+y+z) := by
  linarith [mul_le_mul_of_nonneg_right ha hx,mul_le_mul_of_nonneg_right hb hy,
    mul_le_mul_of_nonneg_right hc hz]

theorem single (x : ℝ) (h : x < 1) :
    1/(2*(1-x))*(1-x) = 1/2 := by
  have p : 0 < 1-x := by linarith
  field_simp

theorem control (a b c : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : 3-(6/7+39/61)/99 ≤ a+b+c) :
    |2-9394/18717*(a+b+c)| ≤ 9394/18717 := by
  rw [abs_le]
  constructor <;> linarith

#print axioms chord
#print axioms endpoint
#print axioms ratio
#print axioms triple
#print axioms sharp
#print axioms lower
#print axioms single
#print axioms control
end BOC.HeightTinamou
