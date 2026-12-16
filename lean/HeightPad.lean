import Mathlib

namespace BOC.HeightPad

theorem chord (u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    (2:ℝ)^(a*u+b*v) ≤ a*2^u+b*2^v := by
  simpa only [smul_eq_mul] using (convexOn_rpow_left (b := (2:ℝ)) (by norm_num)).2
    (Set.mem_univ u) (Set.mem_univ v) ha hb h

theorem root : (2:ℝ)^(1/2:ℝ) ≤ 17/12 := by
  rw [← Real.sqrt_eq_rpow]
  rw [Real.sqrt_le_iff]
  norm_num

theorem deficit (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    (2:ℝ)^x ≤ 1+x-x*(1-x)/6 := by
  rcases le_total x (1/2) with h|h
  · have e := chord 0 (1/2) (1-2*x) (2*x) (by linarith) (by linarith) (by ring)
    rw [show (1-2*x)*0+2*x*(1/2)=x by ring, Real.rpow_zero] at e
    nlinarith [mul_le_mul_of_nonneg_left root hx]
  · have e := chord (1/2) 1 (2-2*x) (2*x-1) (by linarith) (by linarith) (by ring)
    rw [show (2-2*x)*(1/2)+(2*x-1)*1=x by ring, Real.rpow_one] at e
    nlinarith [mul_le_mul_of_nonneg_left root (show 0 ≤ 1-x by linarith),
      sq_nonneg (1-x)]

theorem triangle (x y z m : ℝ) (hm : 0 ≤ m)
    (hx : m ≤ x) (hy : m ≤ y) (hz : m ≤ z) (hu : x ≤ 1) (hv : y ≤ 1)
    (hw : z ≤ 1) (hs : x+y+z=2) :
    (2:ℝ)^x+2^y+2^z ≤ 5-m/6 := by
  have e (a : ℝ) (ha : m ≤ a) (hb : a ≤ 1) :
      (2:ℝ)^a ≤ 1+a-m*(1-a)/6 := by
    nlinarith [deficit a (hm.trans ha) hb]
  have := congrArg (m * ·) hs
  nlinarith only [this, hs, e x hx hu, e y hy hv, e z hz hw]

theorem logs (s m : ℝ) (hp : 0 < s) (hu : s ≤ 5-m/6) :
    m/30 ≤ Real.log 5-Real.log s := by
  have t := Real.log_le_sub_one_of_pos (show 0 < s/5 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at t
  linarith

theorem scale (w d x : ℝ) (hw : 0 < w) (h : d/w/30 ≤ x) : d/30 ≤ w*x := by
  have e := mul_le_mul_of_nonneg_left h hw.le
  rwa [← mul_div_assoc, mul_div_cancel₀ _ hw.ne'] at e

theorem nearest (a b d : ℝ) (hb : b ≤ d) :
    min a (min b d) = min a b := by
  rw [min_eq_left hb]

theorem cover (a b x y s t : ℝ) (hx : x ≤ a+s*t) (hy : b ≤ y+s*t)
    (hc : y ≤ x) : b-a ≤ 2*s*t := by linarith

theorem pad (a b k r t : ℝ) (h : b-a ≤ 2*r*t)
    (hk : 60*r ≤ k) (ht : 0 ≤ t) : b ≤ a+k*(t/30) := by
  nlinarith

theorem pair (u v z : ℝ) : u+z ≤ v+z ↔ u ≤ v := by simp

#print axioms chord
#print axioms root
#print axioms deficit
#print axioms triangle
#print axioms logs
#print axioms scale
#print axioms nearest
#print axioms cover
#print axioms pad
#print axioms pair

end BOC.HeightPad
