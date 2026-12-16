import Mathlib
namespace BOC.HeightOilbird
open Finset

theorem binaryExpand {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ t ∈ s.powerset, ∏ i ∈ t, x i = ∏ i ∈ s, (1+x i) := by
  rw [prod_one_add]

theorem marked (p v n x : ℤ) (e : p ∣ n-x) : p ∣ v-x ↔ p ∣ v-n := by
  constructor
  · intro h
    convert dvd_sub h e using 1
    ring
  · intro h
    convert dvd_add h e using 1
    ring

theorem difference (x y a e : ℝ) (h : |x-a| ≤ e) (g : |y-a| ≤ e) :
    |x-y| ≤ 2*e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem normalized (e a b : ℝ) (he : 0 ≤ e) (h : e ≤ 1/2)
    (ha : |a| ≤ e) (hb : |b| ≤ e) :
    |(1+a)/(1+b)-1| ≤ 4*e := by
  have l : 1/2 ≤ 1+b := by linarith [(abs_le.mp hb).1]
  have p : 0 < 1+b := by linarith
  rw [div_sub_one p.ne', abs_div, abs_of_pos p, div_le_iff₀ p, abs_le]
  obtain ⟨u,v⟩ := abs_le.mp ha
  obtain ⟨w,z⟩ := abs_le.mp hb
  constructor <;> nlinarith

theorem collide (p : ℝ) (hp : 4 ≤ p) :
    1/(p-2) ≤ 2/p := by
  have u : 0 < p-2 := by linarith
  have v : 0 < p := by linarith
  rw [div_le_div_iff₀ u v]
  linarith

theorem small (a b c : ℕ) (h : a ≤ b) (e : b ≤ c) :
    (b-a)+(c-b)=c-a := by omega

theorem sample {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i*(1-f i) ≤ ∑ i ∈ s, f i := by
  exact sum_le_sum fun i hi => mul_le_of_le_one_right (h i hi) (by linarith [h i hi])

theorem weighted {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, |g i| ≤ 1) :
    |∑ i ∈ s, f i*g i| ≤ ∑ i ∈ s, |f i| := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i hi => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (h i hi)

#print axioms binaryExpand
#print axioms marked
#print axioms difference
#print axioms normalized
#print axioms collide
#print axioms small
#print axioms sample
#print axioms weighted
end BOC.HeightOilbird
