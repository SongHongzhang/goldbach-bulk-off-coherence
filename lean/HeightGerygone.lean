import Mathlib

namespace BOC.HeightGerygone

theorem row {K : Type*} [Field K] (d q v j f : K)
    (hd : d ≠ 0) (hq : q ≠ 0) :
    q*(f+d*j)=v ↔ j=v*d⁻¹*q⁻¹-f*d⁻¹ := by
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem nontrivial {K : Type*} [Field K] (c d v : K)
    (hc : c ≠ 0) (hd : d ≠ 0) (hv : v ≠ 0) :
    c*v*d⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hc hv) (inv_ne_zero hd)

theorem complete (a b p : ℕ) (hp : 0 < p) (hb : b < p) :
    (a*p+b)/p=a ∧ (a*p+b)%p=b := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

theorem fractional (a r p : ℝ) (hp : 0 < p) :
    a + r/p = (a*p+r)/p := by field_simp

theorem halfOpen (u v v₀ e : ℝ) (h : v₀-e ≤ u) (k : u ≤ v₀+e)
    (hv : v = v₀) : |u-v| ≤ e := by
  rw [abs_le]
  constructor <;> linarith

theorem edgeExponent (m : ℝ) (h : 499/1000 ≤ m) :
    201/200-m ≤ (26/25)*m := by linarith

theorem totalExponent (m : ℝ) (h : 499/1000 ≤ m) :
    201/200+1/1000-m/50 < 997/1000 := by linarith

theorem floorCost (m : ℝ) (h : 499/1000 ≤ m) :
    201/200-m ≤ 253/500 := by linarith

theorem triangle (h u : ℝ) :
    ((201/200)*h-2*(h/2-u))^2/2=(h/200+2*u)^2/2 := by ring

theorem complement (x a b c d e : ℝ) (hx : x=a+b-c) (ha : a=d+e) :
    x=b-(c-d)+e := by linarith

#print axioms row
#print axioms nontrivial
#print axioms complete
#print axioms fractional
#print axioms halfOpen
#print axioms edgeExponent
#print axioms totalExponent
#print axioms floorCost
#print axioms triangle
#print axioms complement
end BOC.HeightGerygone
