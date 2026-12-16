import Mathlib

namespace BOC.HeightLynx

open Set Finset

theorem cut (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc (1/2) 1))
    (h₀ : f (1/2) = 0) (h₁ : 1/2 < f 1) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ z ∈ Set.Icc (1/2:ℝ) 1, f z = t/2 := by
  apply intermediate_value_Icc (by norm_num : (1/2:ℝ) ≤ 1) hf
  exact ⟨by linarith, by linarith⟩

theorem unitMask (x : ℤ) (h : x = 0 ∨ x = 1) :
    x*x = x ∧ (1-x)*(1-x) = 1-x ∧ x*(1-x) = 0 := by
  rcases h with rfl|rfl <;> norm_num

theorem idempotent {A : Type} [Ring A] (F G D : A)
    (h : F*G=1) (hd : D*D=D) : (G*D*F)*(G*D*F) = G*D*F := by
  calc
    _ = G * D * (F*G) * D * F := by simp [mul_assoc]
    _ = G*D*F := by rw [h, mul_one, mul_assoc G D D, hd]

theorem comp {A : Type} [Ring A] (P : A) (hp : P*P=P) :
    (1-P)*(1-P) = 1-P ∧ P*(1-P) = 0 := by
  simp [sub_mul, mul_sub, hp]

theorem FourierEntry {K : Type} [Field K] (x a b l : K) :
    (l*x)*(a-b) = x*(l*a-l*b) := by ring

theorem offset (p d a h m : ℤ) (h₁ : h*d-a*p=m) : p ∣ h*d-m := by
  exact ⟨a, by linear_combination h₁⟩

theorem dilation (p d a h m u l : ℝ) (hp : p ≠ 0) (hd : d ≠ 0)
    (h₁ : h*d-a*p=m) : u*(l*h)/p = u*l*a/d + u*l*m/(d*p) := by
  rw [← h₁]
  field_simp
  ring

theorem separationBound (x y M n E : ℝ) (h : x ≥ M - E) (g : y ≤ E) (hm : M ≥ n/3) :
    x-y ≥ n/3 - 2*E := by linarith

theorem residual (x y e J : ℝ) (h : J = x-y+e)
    (hxy : x-y ≥ -1/2304) (he : |e| ≤ 1/2304) :
    -1/1152 ≤ J := by linarith [(abs_le.mp he).1]

#print axioms cut
#print axioms unitMask
#print axioms idempotent
#print axioms comp
#print axioms FourierEntry
#print axioms offset
#print axioms dilation
#print axioms separationBound
#print axioms residual

end BOC.HeightLynx
