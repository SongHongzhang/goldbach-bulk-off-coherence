import Mathlib

namespace BOC.HeightHookbill


theorem room (p a t : ℝ) (hp : 4*a ≤ p) (ht : t ≤ a) :
    p/2 ≤ p-a-t := by linarith

theorem failure (u p d : ℝ) (h : u ≤ p) (hd : 0 ≤ d) :
    u*d ≤ p*d := mul_le_mul_of_nonneg_right h hd

theorem unpaid (a b u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |(a-b)-((a-u)-(b-v))| ≤ u+v := by
  rw [abs_le]
  constructor <;> linarith

theorem trim (x y u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min (x+u) (y+v) ≤ min x y + (u+v) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    linarith [min_le_left (x+u) (y+v)]
  · rw [min_eq_right h]
    linarith [min_le_right (x+u) (y+v)]

theorem oddRest (q a b u v : ℝ) :
    (q+a-b) - ((a-u)+(b-v)) = q-2*b+v+u := by ring

theorem evenRest (p a b u v : ℝ) :
    (p-a+b) - ((a-u)+(b-v)) = p-2*a+u+v := by ring

theorem residual (p q a b u v : ℝ) :
    (p-2*a+u)-(q-2*b+v) = p-q-2*(a-b)+u-v := by ring

theorem totalCost (h x y u v c : ℝ)
    (hp : h ≤ min x y + (u+v)) (hc : min x y-c ≤ u+v) :
    h-c ≤ 2*(u+v) := by linarith

theorem shiftThreshold (r h b : ℝ) (hr : r ≠ 0) (hh : h ≠ 0) :
    (1/h)*(h^2*b/r^2) = h*b/r^2 := by field_simp

theorem concentration (x w h : ℝ) (hx : 0 < x) (hw : 0 < w) (hh : 0 < h) :
    (x/(w*h^6))^2/(w^4*(x/w^4)^2)=w^2/h^12 := by field_simp

theorem intervalDensity (t w r h b : ℝ) (ht : 0 < t) (hw : 0 < w)
    (hr : 0 < r) (hh : 0 < h) (hb : 0 < b) :
    (t*r^2/(w*h*b))/(t/w)=r^2/(h*b) := by field_simp

theorem localList (c r h b : ℝ) (hr : 0 < r) (hh : 0 < h) (hb : 0 < b) :
    (c*h^2*b/r^2)*(r^2/(h*b))=c*h := by field_simp

theorem afterPair (p q a b : ℝ) :
    min (q+a-b) (p-a+b) = a+b + min (q-2*b) (p-2*a) := by
  rw [add_min]
  congr 1 <;> ring

#print axioms room
#print axioms failure
#print axioms unpaid
#print axioms trim
#print axioms oddRest
#print axioms evenRest
#print axioms residual
#print axioms totalCost
#print axioms shiftThreshold
#print axioms concentration
#print axioms intervalDensity
#print axioms localList
#print axioms afterPair
end BOC.HeightHookbill
