import Mathlib

namespace BOC.HeightGalah

theorem scale : (2:ℚ)/(1+1.01) < 511/512 := by norm_num

theorem center (m t : ℚ) (hm : 1 < m) :
    2*t/(1-1/m) * ((m-1)/(2*m)) = t := by
  have h : m ≠ 0 := by linarith
  have hh : m-1 ≠ 0 := by linarith
  field_simp

theorem boundary (a b i j : ℕ) (hab : a < b) (h : i=a+1) (hj : j=a) :
    ¬ (j < b ∧ b < i) := by omega

theorem shared (a i : ℕ) (ha : i ≠ a) (hb : i+1 ≠ a) :
    (i < a ∧ i+1 < a) ∨ (a < i ∧ a < i+1) := by omega

theorem inheritSide (i k : ℕ) (hi : i < 512) (hk : k < 512)
    (he : i ≠ 511) (hf : k ≠ 0) : i < 511 ∧ 0 < k := by omega

theorem nontrivial {V : Type*} [AddCommGroup V] (a b x : V)
    (ha : a = 0) (hb : b ≠ 0) (hx : x=a+b) : x ≠ 0 := by
  simpa [hx, ha] using hb

theorem translate (a b : ℂ) (h : a=b*a) (hb : b ≠ 1) : a=0 := by
  have z : (b-1)*a=0 := by rw [sub_mul,one_mul,← h,sub_self]
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hb)

theorem cancel {V : Type*} [Fintype V] [AddCommGroup V] (f : V → ℂ) (b : ℂ)
    (u : V) (h : ∀ v, f (v+u)=b*f v) (hb : b ≠ 1) :
    ∑ v, f v = 0 := by
  apply translate _ b _ hb
  calc
    ∑ v, f v = ∑ v, f (v+u) := (Equiv.sum_comp (Equiv.addRight u) f).symm
    _ = b * ∑ v, f v := by simp_rw [h]; rw [Finset.mul_sum]

theorem weight (p u j b : ℝ) :
    j*(p+u)-p=(j*(1+b)-1)*p+j*(u-b*p) := by ring

theorem split (a b c d : ℝ) : a*b-c*d=(a-c)*b+c*(b-d) := by ring

#print axioms scale
#print axioms center
#print axioms boundary
#print axioms shared
#print axioms inheritSide
#print axioms nontrivial
#print axioms translate
#print axioms cancel
#print axioms weight
#print axioms split

end BOC.HeightGalah
