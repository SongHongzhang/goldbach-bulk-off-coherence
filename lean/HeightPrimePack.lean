import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightPrimePack

theorem unionGrowth (m g a b z : ℕ) (h : m*g*a ≤ b)
    (k : z ≤ m*a) : g*z ≤ b := by
  have := Nat.mul_le_mul_left g k
  nlinarith

theorem exponent (u N b R k : ℕ)
    (hk : 2*b ≤ k*R) (hb : 3*N+3 ≤ b) :
    u*(N+b) + u*(2*N+3) ≤ k*(R*u) := by
  have h := Nat.mul_le_mul_left u (show N+b+(2*N+3) ≤ k*R by omega)
  nlinarith

theorem sumTail (x : ℝ) (n : ℕ) :
    (1-x)*(∑ i ∈ Finset.range n, x^(i+1)) = x-x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ x (n+1)]
    ring

theorem unionBound (a b : ℝ) (h : 0 < a) (k : 2*a*b ≤ a) :
    b < 1 := by
  by_contra! hx
  nlinarith

theorem repair (d p : ℤ) (h : ¬p ∣ d) (u v : ℤ) (hu : u=d+p*v) :
    ¬p ∣ u := by
  intro k
  apply h
  rw [hu] at k
  simpa using dvd_sub k (dvd_mul_right p v)

theorem leftInverse (D E a b x : ℤ) (h : a*D+b*E=1) :
    a*(D*x)+b*(E*x)=x := by
  nlinarith [congrArg (fun z => z*x) h]

theorem batches (b L k R n : ℕ) (hk : k*R ≤ 3*b)
    (hn : n*b ≤ L+b) (hL : b ≤ L) : 2*n*k*R ≤ 12*L := by
  have h := Nat.mul_le_mul_left n hk
  nlinarith

theorem form (x y c d : ℝ) (h : c ≤ d) (hxy : x^2+y^2 ≤ c) :
    x^2 ≤ d ∧ y^2 ≤ d := by
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

#print axioms unionGrowth
#print axioms exponent
#print axioms sumTail
#print axioms unionBound
#print axioms repair
#print axioms leftInverse
#print axioms batches
#print axioms form

end BOC.HeightPrimePack
