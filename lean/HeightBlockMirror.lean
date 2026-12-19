import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightBlockMirror

theorem threshold (u v : ℝ) :
    ((1+u)*(1+v)+(1-u)*(1-v)-(1-u)*(1+v)-(1+u)*(1-v))/4=u*v := by ring

theorem diagonal (d z : ℝ) : d*z*z+d*(1-z^2)=d := by ring

theorem borrow (t b x y c : ℤ) (h : t=x+y+b*c) (u : ℤ) :
    t-(x+b*u)=y+b*(c-u) := by rw [h]; ring

theorem pairForm (a b r : ℝ) :
    2*r*a*b = r*((a+b)^2-(a-b)^2)/2 := by ring

theorem continuant (f : ℕ → ℤ) (h : ∀ j, f (j+2) = -f j) (j : ℕ) :
    f (2*j) = (-1)^j*f 0 ∧ f (2*j+1) = (-1)^j*f 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_right_comm (2*j) 2 1, h, h, ih.1, ih.2, pow_succ]
    constructor <;> ring

theorem removeEntry {ι : Type} (i v : ι) (u x : ι → ℤ) (hv : u v = 0) :
    (x i - u i*x v) + u i * (x v - u v*x v) = x i := by rw [hv]; ring

theorem kernel {ι : Type} (v : ι) (u x : ι → ℤ) (hv : u v = 1) :
    (∀ i, x i - u i*x v = 0) ↔ ∃ a : ℤ, ∀ i, x i = u i*a := by
  constructor
  · intro h
    exact ⟨x v, fun i => sub_eq_zero.mp (h i)⟩
  · rintro ⟨a,ha⟩ i
    rw [ha i,ha v,hv]
    ring

theorem squaredHeight (s d x : ℤ) (h : x=s+d*d) : x-d^2=s := by rw [h]; ring

#print axioms threshold
#print axioms diagonal
#print axioms borrow
#print axioms pairForm
#print axioms continuant
#print axioms removeEntry
#print axioms kernel
#print axioms squaredHeight

end BOC.HeightBlockMirror
