import Mathlib

namespace BOC.AxisFibre

theorem freeze {p b x x' : ℕ} (h : p ∣ b) (hx : b ∣ x) (hy : b ∣ x') :
    p ∣ x ∧ p ∣ x' := ⟨dvd_trans h hx, dvd_trans h hy⟩

theorem clash {p b n x d : ℕ} (h : p ∣ b) (g : p ∣ d) (hx : d ∣ x)
    (hy : b ∣ n-x) (hs : x ≤ n) : p ∣ n := by
  simpa [Nat.add_sub_of_le hs] using dvd_add (dvd_trans g hx) (dvd_trans h hy)

theorem split (x y u v : ℝ) :
    ((x+u)*(y-v)+(x-u)*(y+v))/2 = x*y-u*v := by ring

theorem oneSide {α : Type*} [Fintype α] (a x y : α → ℝ) (u : ℝ) :
    (∑ i, a i * (x i * y i)) - u * ∑ i, a i * y i =
    ∑ i, a i * ((x i-u)*y i) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weightedError {α : Type*} [Fintype α] (a x y : α → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, a i * (x i * y i))^2 ≤
    (∑ i, a i * x i) * ∑ i, a i * x i * y i ^ 2 := by
  let z := fun i => Real.sqrt (a i * x i)
  have hz (i) : z i ^ 2 = a i * x i := Real.sq_sqrt (mul_nonneg (ha i) (hx i))
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (fun i => z i * y i)
  simp_rw [← mul_assoc, ← sq, mul_pow, hz] at h
  simpa only [mul_assoc] using h

theorem volume {b q r t n z : ℝ} (hv : b*q*r = n*z) (ht : z*t ≤ n)
    (hn : 0 ≤ n) : b*q*r*t ≤ n^2 := by
  rw [hv, mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left ht hn

theorem excess {x b p : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hx : b ≤ x) :
    b ≤ p*x := by nlinarith

theorem splitMass (m s z : ℝ) :
    m*(m-z)*s + m*z*s = m^2*s := by ring

#print axioms freeze
#print axioms clash
#print axioms split
#print axioms oneSide
#print axioms weightedError
#print axioms volume
#print axioms excess
#print axioms splitMass

end BOC.AxisFibre
