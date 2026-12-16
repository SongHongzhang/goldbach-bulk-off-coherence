import Mathlib

namespace BOC.HeightForge

def wave {F : Type*} [CommRing F] (x : F) : ℕ → F
  | 0 => 2
  | 1 => x
  | n+2 => x * wave x (n+1) - wave x n

def path {F : Type*} [CommRing F] (x : F) : ℕ → F
  | 0 => 1
  | 1 => x
  | n+2 => x * path x (n+1) - path x n

theorem reciprocal {F : Type*} [CommRing F] (a b : F) (h : a*b=1) (n : ℕ) :
    wave (a+b) n = a^n+b^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wave]; ring
  | one => simp [wave]
  | more n ih ik =>
    rw [wave, ik, ih, pow_succ a (n+1), pow_succ b (n+1), pow_succ a n, pow_succ b n]
    linear_combination (a^n+b^n)*h

theorem sine {F : Type*} [CommRing F] (a b : F) (h : a*b=1) (n : ℕ) :
    (a-b)*path (a+b) n = a^(n+1)-b^(n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [path]
  | one => rw [path]; ring
  | more n ih ik =>
    rw [path,mul_sub,← mul_assoc,mul_comm (a-b) (a+b),mul_assoc,ik,ih]
    rw [pow_succ a (n+2),pow_succ b (n+2),pow_succ a (n+1),pow_succ b (n+1)]
    linear_combination (a^(n+1)-b^(n+1))*h

theorem pair {F : Type*} [Field F] (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x+x⁻¹=y+y⁻¹) : x=y ∨ x*y=1 := by
  have t : (x-y)*(x*y-1)=0 := by
    field_simp at h
    linear_combination h
  simpa [sub_eq_zero] using mul_eq_zero.mp t

theorem remove (a b s l : ℝ) (ha : |a| ≤ l) (hb : |b| ≤ l) (hs : |s| ≤ l) :
    |2*s-a-b| ≤ 4*l := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hs).1,(abs_le.mp hs).2]

theorem unit {F : Type*} [CommRing F] (m t u : F) (h : m=0) :
    (m*t+1)+m*u=1 := by simp [h]

theorem middle (t a b s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hs : 0 < s) :
    Real.log (a*b*s^2/t^2) = Real.log (a/t) + Real.log (b/t) + 2*Real.log s := by
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul ha.ne' hb.ne',Real.log_div ha.ne' ht.ne',Real.log_div hb.ne' ht.ne',
      Real.log_pow,Real.log_pow]
  push_cast
  ring

#print axioms reciprocal
#print axioms sine
#print axioms pair
#print axioms remove
#print axioms unit
#print axioms middle

end BOC.HeightForge
