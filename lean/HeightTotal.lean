import Mathlib

namespace BOC.HeightTotal
theorem lossSlope (q x y z : ℝ) (hq : 1/20 ≤ q) (hQ : q ≤ 1/10)
    (hx : 9/10*q ≤ x) (hX : x ≤ q) (hy : 4/5 ≤ y) (hY : y ≤ 1)
    (hz : 4/5 ≤ z) (hZ : z ≤ 1) :
    2*(1/20)*(9/200)^2*(4/5) ≤ 2*q*x^2*y/z ∧ 2*q*x^2*y/z ≤ 1/400 := by
  have hz' : 0 < z := by linarith
  rw [le_div_iff₀ hz', div_le_iff₀ hz']
  have h : 9/200 ≤ x := by linarith
  have h' : x ≤ 1/10 := by linarith
  constructor
  · calc
      _ ≤ 2*(1/20 : ℝ)*(9/200)^2*(4/5) := by linarith
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 2*(1/10 : ℝ)*(1/10)^2*1 := by gcongr
      _ ≤ _ := by linarith

theorem cover (r : ℝ) (h : 6 ≤ r) :
    1 ≤ (r-2)*(10000*(2*(1/20)*(9/200)^2*(4/5)))/r := by
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem grid (m p : ℝ) (h : 0 < p) (hm : p ≤ m) :
    25/(128*m) < 1/p := by
  rw [div_lt_div_iff₀ (by linarith) h]
  linarith

theorem near (x t y h : ℝ) (ha : y < t) (hb : t ≤ x) (hc : x-y ≤ h) :
    0 ≤ x-t ∧ x-t < h := by constructor <;> linarith

theorem lift (P c t n : ℤ) (h : P ∣ n-c*t) : ∃ k : ℤ, n = c*t+P*k := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, by linarith⟩

theorem floorBound (P M c : ℤ) (hp : 8*M < P) (hm : 0 < M)
    (hc : c = P/(8*M)) :  P ≤ 16*M*c ∧ 8*M*c ≤ P := by
  have hx : 1 ≤ c := by
    rw [hc, Int.le_ediv_iff_mul_le (by omega : 0 < 8*M)]
    linarith
  have hl : c*(8*M) ≤ P := (Int.le_ediv_iff_mul_le (by omega : 0 < 8*M)).mp hc.le
  have hu : P < (c+1)*(8*M) := (Int.ediv_lt_iff_lt_mul (by omega : 0 < 8*M)).mp (by omega)
  constructor <;> nlinarith

theorem tiny (x y e : ℝ) (hx : |x| < 1/512)
    (he : |e| < 1/1024) (h : y=x+e) : |y| < 1/256 := by
  rw [h]
  linarith [abs_add_le x e]

theorem wrap (x y e : ℝ) (hx : |x| ≤ 3/8)
    (he : |e| < 1/1024) (h : y=x+e) : |y| < 1/2 := by
  rw [h]
  linarith [abs_add_le x e]

theorem robust (x y e : ℝ) (hx : 1/128 ≤ |x|)
    (he : |e| < 1/1024) (h : y=x+e) : 1/256 < |y| := by
  have hr := abs_sub y e
  rw [show y-e=x by linarith] at hr
  linarith

#print axioms lossSlope
#print axioms cover
#print axioms grid
#print axioms near
#print axioms lift
#print axioms floorBound
#print axioms tiny
#print axioms wrap
#print axioms robust

end BOC.HeightTotal
