import Mathlib

namespace BOC.HeightMoa
open Finset

theorem unshifted (x y n : ℤ)
    (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0)
    (h : (x+y-n)%3 = 0) : x % 3 ≠ n % 3 ∧ y % 3 ≠ n % 3 := by
  omega

theorem shifted (x y n : ℤ)
    (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) (hn : n % 3 ≠ 0)
    (h : (x+y-n)%3 ≠ 0) : x % 3 = n % 3 ∨ y % 3 = n % 3 := by
  omega

theorem potential (x y n a b i j : ℤ) :
    (2*x-n+a+2*b*i)+(2*y-n+a+2*b*j)=2*(a-(n-x-y)+b*(i+j)) := by ring

theorem negativeLine (a D t : ℝ) (h : a ≤ D) (hd : D ≤ t) (ht : t ≤ 2*D) :
    a-2*D ≤ a-t ∧ a-t ≤ 0 := by constructor <;> linarith

theorem positiveLine (a b D t e m : ℝ)
    (ha : a ≤ D) (hb : 2*D+e ≤ a+b) (hp : 0 ≤ b)
    (hd : D-e ≤ t) (ht : t ≤ 2*D+e) (hm : 1 ≤ m) (hn : m ≤ 2) :
    0 ≤ a-t+b*m ∧ a-t+b*m ≤ 2*b+e := by
  constructor <;> nlinarith

theorem wrongSign (v f B : ℝ) (h : 0 ≤ v) (k : v ≤ B) :
    -(B*max (-f) 0) ≤ v*f := by
  rcases le_total f 0 with e|e
  · rw [max_eq_left (by linarith : 0 ≤ -f)]
    nlinarith
  · rw [max_eq_right (by linarith : -f ≤ 0)]
    nlinarith

theorem margins (s t : Finset ℕ) (u : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ x ∈ s, ∑ y ∈ t, (u x+u y)*f x y) =
    (∑ x ∈ s, u x*∑ y ∈ t, f x y) + ∑ y ∈ t, u y*∑ x ∈ s, f x y := by
  simp only [add_mul, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]

theorem normBound (s : Finset ℕ) (u f : ℕ → ℝ) (b : ℝ)
    (h : ∀ x ∈ s, |u x| ≤ b) :
    (∑ x ∈ s, u x*f x) ≤ b*∑ x ∈ s, |f x| := by
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _))

theorem combine (a R B E J S M Z L : ℝ)
    (h : a*R-J*S ≤ M) (k : -(B*E) ≤ Z) (p : M+Z ≤ L) :
    a*R ≤ J*S+B*E+L := by linarith

#print axioms unshifted
#print axioms shifted
#print axioms potential
#print axioms negativeLine
#print axioms positiveLine
#print axioms wrongSign
#print axioms margins
#print axioms normBound
#print axioms combine

end BOC.HeightMoa
