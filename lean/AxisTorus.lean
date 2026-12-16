import Mathlib

namespace BOC.AxisTorus

theorem reflectSum {K : Type*} [CommRing K] (t : K) {x y w : ℕ} (hy : y ≤ w) :
    t^y*(t^x-t^(w-y)) = t^(x+y)-t^w := by
  rw [mul_sub, ← pow_add, ← pow_add, Nat.add_sub_of_le hy, add_comm]

theorem full {K : Type*} [CommRing K] :
    (!![(1 : K),1,1; 1,1,0; 1,0,1]).det = -1 := by
  simp [Matrix.det_fin_three]

theorem zero {K : Type*} [CommRing K] (t : K) :
    (!![1-t^7,1-t^3,1-t^4; t-t^7,t-t^3,0; t^6-t^7,0,t^6-t^4]).det = 0 := by
  simp [Matrix.det_fin_three]
  ring

theorem minor {K : Type*} [CommRing K] (t : K) :
    (1-t^7)*(t-t^3)-(1-t^3)*(t-t^7) = (1-t)*(t^7-t^3) := by ring

theorem greedy {l a b r : ℕ} (h : a+b=l) (ha : a ≤ r) (hb : b ≤ r) :
    l ≤ 2*r := by omega

theorem recover {m k l r : ℕ} (h : m ≤ k+l) (h' : l ≤ 2*r) :
    (m : ℤ)-2*r ≤ k := by omega

theorem complete {a r u v z : ℕ} (h : a ≤ 2*r) (hu : u ≤ a) (hv : v ≤ a)
    (hz : z ≤ a+u+v) : z ≤ 6*r := by omega

theorem tail {q D a m : ℕ} (h : q*a ≤ D*m) (hq : 0 < q) :
    a ≤ D*m/q := (Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm])

#print axioms reflectSum
#print axioms full
#print axioms zero
#print axioms minor
#print axioms greedy
#print axioms recover
#print axioms complete
#print axioms tail

end BOC.AxisTorus
