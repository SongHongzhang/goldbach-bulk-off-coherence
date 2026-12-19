import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BOC.HeightStepPair

noncomputable def avg (s : Finset ℤ) (f : ℤ → ℝ) (t : ℤ) : ℝ :=
  (∑ i ∈ s, f (t+i)) / s.card

theorem commute (s r : Finset ℤ) (f : ℤ → ℝ) (t : ℤ) :
    avg s (avg r f) t = avg r (avg s f) t := by
  simp only [avg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]
  apply congrArg (fun x : ℝ => x * (s.card:ℝ)⁻¹ * (r.card:ℝ)⁻¹)
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [add_right_comm t i j]

theorem subAvg (s : Finset ℤ) (f g : ℤ → ℝ) (t : ℤ) :
    avg s (fun x => f x - g x) t = avg s f t - avg s g t := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem exchange (s r : Finset ℤ) (f : ℤ → ℝ) (t : ℤ) :
    avg s f t - f t - (avg r f t - f t) =
      avg r (fun x => avg s f x - f x) t -
      avg s (fun x => avg r f x - f x) t := by
  rw [subAvg, subAvg, commute s r]
  ring

theorem recover (p q u v qu qv pu pv du dv a b : ℝ)
    (hp : 0 < p) (hq : 0 < q)
    (e : qu-qv=du+u/q-a) (g : pv-pu=dv+v/p-b) :
    (p*u+q*v)/(p+q) = p*q/(p+q)*((qu-qv-du+a)+(pv-pu-dv+b)) := by
  have e' : qu-qv-du+a=u/q := by linarith
  have g' : pv-pu-dv+b=v/p := by linarith
  have hh : 0 < p+q := add_pos hp hq
  rw [e', g']
  field_simp

theorem oneSide (p q u v qu qv pv du a : ℝ)
    (hp : 0 < p) (hq : 0 < q)
    (e : qu-qv=du+u/q-a) (g : u-v=qu-pv) :
    (p*u+q*v)/(p+q) = q*(qu-qv-du+a-(qu-pv)/(p+q)) := by
  have e' : qu-qv-du+a=u/q := by linarith
  have hh : 0 < p+q := add_pos hp hq
  rw [e', ← g]
  field_simp
  ring

theorem upper (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p*q/(p+q)*((4-1/q)+(4-1/p)) ≤ 2*(p+q)-1 := by
  have hh : 0 < p+q := add_pos hp hq
  field_simp
  nlinarith [sq_nonneg (p-q)]

theorem combine (p q k l : ℝ) (h : p+q=2*l) (a : p*q=l^2-k) (hl : 0<l) :
    (8*p*q+12)/(p+q)-5 = 4*l-5+(6-4*k)/l := by
  rw [h, show 8*p*q=8*(l^2-k) by rw [← a]; ring]
  field_simp
  ring

theorem scale (x z d g c : ℝ) (hg : 0 < g) :
    x*(z*g)/d * (c/(z*g)) = x*z/d*(c/z) := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hd : d = 0
  · simp [hd]
  field_simp

theorem pass (j f a e : ℝ) (u : -j-f≤e) (v : f-a≤e)
    (w : a≤1/2304) (small : 2*e≤1/2304) : -1/1152≤j := by linarith

#print axioms commute
#print axioms subAvg
#print axioms exchange
#print axioms recover
#print axioms oneSide
#print axioms upper
#print axioms combine
#print axioms scale
#print axioms pass

end BOC.HeightStepPair
