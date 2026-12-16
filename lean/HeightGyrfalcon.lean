import Mathlib

namespace BOC.HeightGyrfalcon
open Finset

theorem paths (n p z a b c d : ℝ) :
    p+(n-p-a) = n-a ∧
    (z-c)+(n-p-a) = n-(a+c-(z-p)) ∧
    (z-c)+(n-p-d) = n-(c+d-(z-p)) ∧
    (z-b)+(n-p-d) = n-(b+d-(z-p)) ∧
    (z-b)+(n-z) = n-b ∧
    (z-b)+(n-p-a) = n-(a+b-(z-p)) := by
  repeat' apply And.intro
  all_goals ring

theorem windows (D a b c d g : ℝ)
    (ha : D ≤ a) (hb : a ≤ D+D/100) (hc : D ≤ b) (hd : b ≤ D+D/100)
    (he : 55*D/100 ≤ c) (hf : c ≤ 56*D/100)
    (hi : 55*D/100 ≤ d) (hj : d ≤ 56*D/100)
    (hk : -D/100 ≤ g) (hl : g ≤ D/100) :
    15*D/10 ≤ a+c-g ∧ a+c-g ≤ 16*D/10 ∧
    15*D/10 ≤ b+d-g ∧ b+d-g ≤ 16*D/10 ∧
    108*D/100 ≤ c+d-g ∧ c+d-g ≤ 114*D/100 := by
  repeat' apply And.intro
  all_goals linarith

theorem telescoping (u v : ℕ → ℝ) (p z x y r t q : ℕ) :
    (u p+v q) - (u p+v r) + (u x+v r) - (u x+v t)
      + (u y+v t) - (u y+v z) = v q-v z := by ring

theorem sign (a b c d g : ℝ) :
    -a+(a+c-g)-(c+d-g)+(b+d-g)-b = -g := by ring

theorem transport (s : Finset ℕ) (f : ℕ → ℝ) (e : Equiv.Perm ℕ)
    (h : s.map e.toEmbedding = s) :
    ∑ p ∈ s, (f p-f (e p)) = 0 := by
  have h' : ∑ p ∈ s, f (e p) = ∑ p ∈ s, f p := by
    calc
      _ = ∑ p ∈ s.map e.toEmbedding, f p := (sum_map _ _ _).symm
      _ = _ := by rw [h]
  rw [sum_sub_distrib,h',sub_self]

theorem product (s t : Finset ℕ) (f g : ℕ → ℝ)
    (h : ∑ i ∈ s, f i = 1) (k : ∑ j ∈ t, g j = 1) :
    ∑ i ∈ s, ∑ j ∈ t, f i*g j = 1 := by
  simp_rw [← mul_sum, k, mul_one, h]

theorem load (s : Finset ℕ) (f : ℕ → ℝ) (M N e : ℝ) (hm : 0 < M)
    (hn : 0 < N) (h : ∀ i ∈ s, |f i| ≤ 1/M*(1/N))
    (hcard : (s.card:ℝ) ≤ e*M) :
    |∑ i ∈ s, f i| ≤ e/N := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ e*M*(1/M*(1/N)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = e/N := by field_simp

theorem lineBudget (t W F H : ℝ) (ht : 0 < t) (hw : 0 < W)
    (hf : 0 < F) (hh : 0 < H) :
    t/W * (1/(t/(F*H))) = F*H/W := by field_simp

#print axioms paths
#print axioms windows
#print axioms telescoping
#print axioms sign
#print axioms transport
#print axioms product
#print axioms load
#print axioms lineBudget

end BOC.HeightGyrfalcon
