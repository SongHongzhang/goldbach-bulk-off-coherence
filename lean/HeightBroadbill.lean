import Mathlib

namespace BOC.HeightBroadbill

theorem entropySplit (t a b h q : ℝ) :
    t*h+(1-t)*(h+(1-q)*a+q*b)=h+(1-q)*((1-t)*a)+q*((1-t)*b) := by ring

theorem logTerm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * Real.log (b/a) ≤ b-a := by
  have e := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  convert e using 1
  field_simp

theorem logAverage (a b q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hq' : q < 1) :
    (1-q)*Real.log ((a/(a+b))/(1-q))+q*Real.log ((b/(a+b))/q) ≤ 0 := by
  have e := logTerm (1-q) (a/(a+b)) (by linarith) (by positivity)
  have f := logTerm q (b/(a+b)) hq (by positivity)
  have g : a/(a+b)+b/(a+b)=1 := by rw [← add_div, div_self (by positivity)]
  linarith

theorem roundWindow (x d y : ℝ) (hx : 0 ≤ x) (hd : x*x=d)
    (hl : x ≤ y) (hu : y ≤ x+1/(4*(x+1))) :
    d ≤ y*y ∧ y*y < d+1/2 := by
  have h : (y-x)*(4*(x+1)) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4*(x+1))).mp (by linarith)
  have h' : 0 ≤ (y-x)*x := by exact mul_nonneg (by linarith) hx
  have k : 0 ≤ (y-x)*(1-(y-x)) := by
    apply mul_nonneg <;> nlinarith
  constructor <;> nlinarith

theorem distinctPlaces (u v : ℕ) (h : u < v) (g : v < u) : False := by omega

theorem forcedFactor (l c : ℕ) (hc : 0 < c) (h : l ∣ c) : l ≤ c :=
  Nat.le_of_dvd hc h

theorem heightSum (r h f : ℝ) (hr : 0 < r) (he : (r-1)*f ≤ r*h) :
    (1-1/r)*f ≤ h := by
  field_simp
  linarith

theorem rowWeight (r a b : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : a ≤ b) :
    r*a^2 ≤ r*b^2 := by
  exact mul_le_mul_of_nonneg_left (by nlinarith) hr

#print axioms entropySplit
#print axioms logTerm
#print axioms logAverage
#print axioms roundWindow
#print axioms distinctPlaces
#print axioms forcedFactor
#print axioms heightSum
#print axioms rowWeight

end BOC.HeightBroadbill
