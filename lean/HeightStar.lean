import Mathlib

namespace BOC.HeightStar
open Finset
variable {ι : Type*} [Fintype ι]

theorem force (x y : ι → ℕ) (h : ∀ i, x i ≤ y i)
    (hs : ∑ i, x i = ∑ i, y i) : ∀ i, x i = y i := by
  intro i
  by_contra hn
  have ht := sum_lt_sum (s := univ) (f := x) (g := y)
    (fun j _ => h j) ⟨i, mem_univ _, lt_of_le_of_ne (h i) hn⟩
  omega

theorem marginal (x y : ι → ℕ) (b : ℕ) :
    ∑ i, (x i*b+y i) = (∑ i, x i)*b + ∑ i, y i := by
  rw [sum_add_distrib, sum_mul]

theorem injectivePair (x y b i j : ℕ) (hi : i < b) (hj : j < b)
    (he : x*b+i=y*b+j) : x=y ∧ i=j := by
  have h : x=y := by
    rcases lt_trichotomy x y with h|h|h
    · have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
      nlinarith
    · exact h
    · have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
      nlinarith
  subst y
  exact ⟨rfl,by omega⟩

theorem incidence {α : Type*} [Fintype α] [DecidableEq α]
    (f : ι → α) (g : α → ℝ) :
    ∑ i, g (f i) = ∑ a, ∑ i, if f i = a then g a else 0 := by
  rw [sum_comm (s := (univ : Finset α))]
  simp

theorem uniformProduct {α : Type*} [Fintype α] [DecidableEq α]
    (f : ι → α) (d : α → ℤ) (n : ℕ)
    (h : ∀ a, (univ.filter (fun i => f i = a)).card = n) :
    ∏ i, d (f i) = (∏ a, d a)^n := by
  calc
    _ = ∏ i, ∏ a, if f i = a then d a else 1 := by simp
    _ = ∏ a, ∏ i, if f i = a then d a else 1 := prod_comm
    _ = _ := by simp_rw [← prod_filter, prod_const, h, prod_pow]

theorem joint (A R n : ℕ) (hn : R ∣ n) :
    (n/R)*R*A=n*A := by rw [Nat.div_mul_cancel hn]

theorem restrictLoss (a b h c : ℝ) (hc : h ≤ a+c) (he : a ≤ b) :
    h-b ≤ c := by linarith

theorem epsilon (x y t : ℝ) (ht : 0 ≤ t)
    (h : ∀ e : ℝ, 0 < e → x ≤ y+t*e) : x ≤ y := by
  by_contra! hn
  have hd : 0 < t+1 := by linarith
  have he := h ((x-y)/(t+1)) (div_pos (by linarith) hd)
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hd] at he
  nlinarith

#print axioms force
#print axioms marginal
#print axioms injectivePair
#print axioms incidence
#print axioms uniformProduct
#print axioms joint
#print axioms restrictLoss
#print axioms epsilon

end BOC.HeightStar
