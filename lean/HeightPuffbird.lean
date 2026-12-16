import Mathlib
namespace BOC.HeightPuffbird

theorem exchange {R : Type*} [AddCommGroup R] (a b c e : R) :
    (a + e) + (b + e) + (c + e) = (a + b + c + e) + e + e := by
  abel

theorem hidden (u v w p : ℝ) (h : u+v+w = p) :
    ((u+(p-u)) + (v+(p-v)) + (w+(p-w))) - (u+v+w) - 2*p = 0 := by
  linarith

theorem row (u v w p : ℝ) (h : u+v+w = p) :
    p-u = v+w ∧ p-v = u+w ∧ p-w = u+v := by
  constructor
  · linarith
  constructor <;> linarith

theorem blind (a b c : ℝ) :
    (a*(b+c)+b*(a+c)+c*(a+b))=2*(a*b+b*c+c*a) := by ring

theorem density (a b c f : ℝ) (h : b=3*c) (k : a=2*c) :
    f-a+b-c=f := by linarith

theorem collision (a b z q : ℝ) (hz : 0 < z) (ha : z < a) (hb : z < b)
    (hq : q ≤ z^2) : q < a*b :=
  lt_of_le_of_lt hq (by rw [sq]; exact mul_lt_mul ha hb.le hz (by linarith))

theorem line (m u r v : ℝ) (h : |m| ≤ u) (h' : 2*u < v)
    (k : |r| ≤ u) : m-v < r ∧ r < m+v := by
  rw [abs_le] at h k
  constructor <;> linarith

#print axioms exchange
#print axioms hidden
#print axioms row
#print axioms blind
#print axioms density
#print axioms collision
#print axioms line
end BOC.HeightPuffbird
