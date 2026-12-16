import Mathlib

namespace BOC.HeightHoopoe

theorem layer (x y : ℚ) :
    (x+y)/2 + x*(x-1)/2 + y*(y-1)/2 - x*y = (x-y)^2/2 := by ring

theorem energy {ι : Type*} [Fintype ι] (x y : ι → ℚ) (d : ℚ)
    (hx : ∑ i, x i=d) (hy : ∑ i, y i=d) :
    d + ∑ i, (x i*(x i-1)/2 + y i*(y i-1)/2 - x i*y i) =
      ∑ i, (x i-y i)^2/2 := by
  have h : d = ∑ i, (x i+y i)/2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hx, hy]
    ring
  rw [h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem splitEntry (x y z t : ℚ) (ht : t+x-y ≠ 0)
    (hu : t+x-z ≠ 0) (hv : t+z-y ≠ 0) :
    t/(t+x-y) - t/(t+x-z)*(t/(t+z-y)) =
      ((x-z)/(t+x-z)) * (t/(t+x-y)) * ((z-y)/(t+z-y)) := by
  field_simp
  ring

theorem oddUnit {k l : ℕ} (h : k < l) (m : ℤ) (hm : Odd m) :
    Odd ((2:ℤ)^(l-k)+m) := by
  exact (even_two.pow_of_ne_zero (by omega : l-k ≠ 0)).add_odd hm

theorem slope (a b c d : ℚ) (h : a=b+d-c) :
    d-(a-b)=c := by linarith

theorem simultaneous (t r u : ℝ) :
    (r+t*u)-t*(r+u)=(1-t)*r := by ring

theorem readRank (t r u v : ℝ) (h : t ≠ 1) (hx : v=r+u) :
    (r+t*u-t*v)/(1-t)=r := by
  rw [hx, simultaneous, mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm h))]

theorem combine (N d c k : ℤ) :
    (N*d-k)-N*(d-c) = N*c-k := by ring

#print axioms layer
#print axioms energy
#print axioms splitEntry
#print axioms oddUnit
#print axioms slope
#print axioms simultaneous
#print axioms readRank
#print axioms combine

end BOC.HeightHoopoe
