import Mathlib

namespace BOC.HeightCurrawong

theorem complementary (u : ℝ) (b : Bool)
    (hp : b = true → u = 1) (h : 0 ≤ u) :
    0 ≤ u - if b then 1 else 0 := by
  cases b
  · simpa
  · simp [hp]

theorem discriminant (a b t u j v : ℤ) (hv : t*a+u*b=v) :
    t*(a+u*j)+u*(b-t*j)=v := by
  linear_combination hv

theorem interval (x v c : ℝ) :
    c < x*(v-x) ↔ (2*x-v)^2 < v^2-4*c := by
  constructor <;> intro h <;> nlinarith

theorem likelihood (a b : ℝ) (ha : 0 < a) (hb : b ≤ a) (hc : a < 1) :
    b/a ≤ (1-b)/(1-a) := by
  rw [div_le_div_iff₀ ha (by linarith)]
  linarith

theorem singular (p : ℝ) (hp : 2 < p) :
    (1-1/p)/(1-2/p) = (p-1)/(p-2) := by
  have h : 0 < p := by linarith
  have h' : p-2 ≠ 0 := by linarith
  have h'' : 1-2/p ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((div_lt_one h).mpr hp))
  field_simp

theorem errorPower : (995/1000:ℚ)+2/1000 < 998/1000 := by norm_num

theorem signedTotal (c d b a e : ℝ) :
    c+(b-d)-(b+(a-e))=(c-a)-(d-e) := by ring

theorem budget (j n s a r b d : ℝ)
    (he : j = n*(s-a)+r-b-d)
    (h : b+d-n*(s-a+1/2304) ≤ r) :
    -(n/2304) ≤ j := by
  linarith

#print axioms complementary
#print axioms discriminant
#print axioms interval
#print axioms likelihood
#print axioms singular
#print axioms errorPower
#print axioms signedTotal
#print axioms budget

end BOC.HeightCurrawong
