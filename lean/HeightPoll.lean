import Mathlib

namespace BOC.HeightPoll

open Finset

theorem twice (r t : ℤ) : (1+(r-t))-(1-(r-t))=2*(r-t) := by ring

theorem pad {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, (1+f i)) = (s.card:ℤ) + ∑ i ∈ s, f i ∧
    (∑ i ∈ s, (1-f i)) = (s.card:ℤ) - ∑ i ∈ s, f i := by
  simp [sum_add_distrib, sum_sub_distrib]

theorem signStep (x : ℤ) :
    (if x+1 > 0 then (1:ℝ) else if x+1 < 0 then -1 else 0) -
    (if x > 0 then (1:ℝ) else if x < 0 then -1 else 0) =
    (if x = -1 then (1:ℝ) else 0) + (if x = 0 then (1:ℝ) else 0) := by
  split_ifs <;> first | omega | norm_num

theorem sumStep (f g : ℕ → ℝ) (k : ℕ) (h : f 0 = 0)
    (hs : ∀ j, f (j+1)-f j=g j+g (j+1)) :
    f k = ∑ j ∈ range k, (g j + g (j+1)) := by
  simp_rw [← hs]
  rw [sum_range_sub, h, sub_zero]

theorem chooseOrder (a b i j : ℕ) (h : b ≤ a) (hij : j ≤ i) :
    a.choose j * b.choose i ≤ a.choose i * b.choose j := by
  by_cases hb : i ≤ b
  · have e : a.choose j * b.choose i * a.choose b =
        a.choose i * (a-i).choose (b-i) * a.choose j := by
      rw [← Nat.choose_mul (n:=a) hb]
      ring
    have hn : (a-i).choose (b-i) ≤ (a-j).choose (b-j) := by
      rw [← Nat.choose_symm (show b-i ≤ a-i by omega),
        ← Nat.choose_symm (show b-j ≤ a-j by omega),
        show a-i-(b-i)=a-b by omega, show a-j-(b-j)=a-b by omega]
      exact Nat.choose_le_choose _ (by omega)
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos h)
    rw [e]
    calc
      _ ≤ a.choose i * (a-j).choose (b-j) * a.choose j := by gcongr
      _ = _ := by
        rw [mul_assoc, mul_comm ((a-j).choose (b-j)), ← Nat.choose_mul (n:=a) (hij.trans hb)]
        ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : b < i)]

theorem best (x y u : ℝ) (h : y ≤ x) (hu : u ≤ 1) :
    u*x - u*y ≤ x-y := by nlinarith

theorem variance (r x : ℝ) :
    (1-r)^2 + r^2 + 2*r*(1-r)*x = 1-2*r*(1-r)*(1-x) := by ring

theorem scale (j g d e b c f : ℝ) (h : j=g*d+e)
    (k : b*f=g*d+c) : j=b*f+e-c := by linarith

#print axioms twice
#print axioms pad
#print axioms signStep
#print axioms sumStep
#print axioms chooseOrder
#print axioms best
#print axioms variance
#print axioms scale
end BOC.HeightPoll
