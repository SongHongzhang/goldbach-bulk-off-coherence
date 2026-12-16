import Mathlib

namespace BOC.HeightMid

theorem corner {r t : ℕ} (z : ℚ) (a : ℕ → ℕ → ℚ)
    (hz : ∀ i j, j+t < i → a i j = 0) (hd : ∀ i, a (i+t) i = z) :
    (Matrix.of fun i j : Fin r => a (i.val+t) j.val).det = z^r := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [hd]
  · intro i j h
    have h' : j < i := h
    exact hz _ _ (Nat.add_lt_add_right h' t)

def posExp (d r t : ℤ) : ℤ := r * min t (d-r)

theorem posMid {m t : ℤ} (ht : t ≤ m) :
    posExp (2*m+1) (m+1) t - posExp (2*m+1) m t = t := by
  unfold posExp
  rw [min_eq_left (show t ≤ 2*m+1-(m+1) by omega),
    min_eq_left (show t ≤ 2*m+1-m by omega)]
  ring

theorem negMid {m t : ℤ} (ht : -m ≤ t) :
    posExp (2*m+1) (2*m+1-(m+1)) (-t) -
      posExp (2*m+1) (2*m+1-m) (-t) = t := by
  rw [show 2*m+1-(m+1) = m by ring, show 2*m+1-m = m+1 by ring]
  linarith [posMid (m := m) (t := -t) (by omega)]

theorem distance (m : ℤ) :
    (m+1)*(2*m+1-(m+1)) = m*(2*m+1-m) := by ring

theorem condense (t a r : ℚ) :
    (t-a+r)*(a+r) - (t-a)*a = r*(t+r) := by ring

theorem combine {ι : Type*} (s : Finset ι) (x y t w : ι → ℝ)
    (h : ∀ i ∈ s, x i-y i=t i) (a b c : ℝ) :
    (a+c+(∑ i ∈ s, x i*w i)) - (b+c+(∑ i ∈ s, y i*w i)) =
      a-b+∑ i ∈ s, t i*w i := by
  have e : (∑ i ∈ s, x i*w i) - (∑ i ∈ s, y i*w i) = ∑ i ∈ s, t i*w i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [← h i hi, sub_mul]
  rw [← e]
  ring

#print axioms corner
#print axioms posMid
#print axioms negMid
#print axioms distance
#print axioms condense
#print axioms combine
end BOC.HeightMid
