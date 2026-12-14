import Mathlib

noncomputable section
namespace BOC.TwinRough
open Finset

theorem collision {K : Type*} [Field K] {x y u v : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : x+y=u+v) (e : x⁻¹+y⁻¹=u⁻¹+v⁻¹) :
    x+y=0 ∨ (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  by_cases hh : x+y=0
  · exact Or.inl hh
  right
  field_simp at e
  have he : x*y = u*v := by
    apply mul_left_cancel₀ hh
    calc
      _ = (u+v)*(x*y) := by rw [h]
      _ = _ := by linear_combination -e
  have hz : (x-u)*(x-v)=0 := by linear_combination x*h - he
  rcases mul_eq_zero.mp hz with a | a
  · left
    exact ⟨sub_eq_zero.mp a,by linear_combination h-a⟩
  · right
    exact ⟨sub_eq_zero.mp a,by linear_combination h-a⟩

theorem orbit {p L : ℝ} (hp : 1 < p)
    (hm : (p-1)*L^4 ≤ 3*p^2*(p-1)^2) : L^4 ≤ 3*p^3 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  exact hm.trans (by nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hp.le)])

theorem density {p : ℝ} (hp : 0 < p) :
    1-(3*p-2)/p^2 = (1-1/p)*(1-2/p) ∧
    1-(2*p-1)/p^2 = (1-1/p)^2 := by
  constructor <;> field_simp <;> ring

theorem exponents :
    (1/2:ℝ)+3/8+3/100 < 1 ∧ (1/5:ℝ) < (2/5)*(3/4) := by
  norm_num

theorem remove {ι : Type*} (s : Finset ι) (f : ι → ι) (P U V : ι → ℝ)
    (hs : ∑ i ∈ s, U i*V (f i) = ∑ i ∈ s, V i*U (f i)) :
    let R := fun g : ι → ℝ => ∑ i ∈ s, g i * g (f i)
    R (P+U) + R (P+V) - R (P+U+V) = R P - 2*∑ i ∈ s, U i * V (f i) := by
  dsimp only [Pi.add_apply]
  simp only [add_mul,mul_add,sum_add_distrib]
  linarith

theorem price {ι : Type*} (s : Finset ι) (u g w : ι → ℝ)
    {d a b : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, u i ≤ d*g i)
    (ha : 0 ≤ a) (hb : b = a - ∑ i ∈ s, w i*u i) :
    -(d * ∑ i ∈ s, w i*g i) ≤ b := by
  have hh := sum_le_sum (s := s) fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
  simp_rw [← mul_left_comm d, ← mul_sum] at hh
  linarith

theorem transfer {J X U V e t M ε : ℝ} (hx : M-ε+e+2*t ≤ X)
    (h : X+2*(U-V)-M-e ≤ J) (hu : 0 ≤ U) (hv : V ≤ t) : -ε ≤ J := by
  linarith

end BOC.TwinRough
#print axioms BOC.TwinRough.collision
#print axioms BOC.TwinRough.orbit
#print axioms BOC.TwinRough.density
#print axioms BOC.TwinRough.exponents
#print axioms BOC.TwinRough.remove
#print axioms BOC.TwinRough.price
#print axioms BOC.TwinRough.transfer
