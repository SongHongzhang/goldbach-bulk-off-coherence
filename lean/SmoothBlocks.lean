import Mathlib

namespace BOC.SmoothBlocks
open Finset

def row (a b i j : Bool) : ℤ := if a = i ∧ b = j then 0 else 1

def hit (a b : Bool) : ℤ := if a = false ∧ b = false then 1 else 0

theorem plus (a b : Bool) :
    row a b true false + row a b false true + row a b true true - 2 =
    hit a b := by
  cases a <;> cases b <;> decide

theorem minus (a b : Bool) : row a b false false - 1 = -hit a b := by
  cases a <;> cases b <;> decide

theorem signs (a b : ℤ) :
    (if 0 ≤ a*b then 1 else -1 : ℤ) * |a*b| = a*b := by
  split
  · rw [abs_of_nonneg (by assumption), one_mul]
  · rw [abs_of_neg (by omega), neg_one_mul, neg_neg]

theorem paired (a b m k : ℝ) :
    (a-m)*(b-k) - a*b = m*k-a*k-m*b := by ring

theorem restrictSupport (x p r Y T : ℝ) (e : x = p*r) (h : x ≤ Y)
    (hp : 0 < p) (ht : Y < p*T) : r < T := by
  apply (mul_lt_mul_iff_right₀ hp).mp
  linarith

theorem cancel {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (f : ι → ι) (hs : ∀ i ∈ s, f i ∈ s)
    (hf : ∀ i ∈ s, f (f i) = i)
    (ha : ∀ i ∈ s, a (f i) = -a i) : ∑ i ∈ s, a i = 0 := by
  have e : ∑ i ∈ s, a i = ∑ i ∈ s, -a i :=
    sum_bij' (fun i _ => f i) (fun i _ => f i) hs hs hf hf
      (fun i hi => by rw [ha i hi, neg_neg])
  rw [sum_neg_distrib] at e
  omega

theorem localValue (b r a : ℚ) :
    2*(r+(b-r)/2)-b-a = r-a := by ring

theorem total {ι : Type*} (s : Finset ι) (b r a w : ι → ℚ)
    (h : ∀ i ∈ s, r i - a i = w i) :
    2*(∑ i ∈ s, (r i+(b i-r i)/2)) - (∑ i ∈ s, b i) - (∑ i ∈ s, a i) =
    ∑ i ∈ s, w i := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i hi => (localValue _ _ _).trans (h i hi)

theorem enough (j d u l b a s e err : ℝ) (hu : 0 < u)
    (h : j = d + u*(2*l-b-a) - s + err)
    (he : -e ≤ err) (hl : (b+a+(s-d-1/1152+e)/u)/2 ≤ l) :
    -1/1152 ≤ j := by
  have k : (s-d-1/1152+e)/u ≤ 2*l-b-a := by linarith
  have z := (div_le_iff₀ hu).mp k
  nlinarith

end BOC.SmoothBlocks
#print axioms BOC.SmoothBlocks.plus
#print axioms BOC.SmoothBlocks.minus
#print axioms BOC.SmoothBlocks.signs
#print axioms BOC.SmoothBlocks.paired
#print axioms BOC.SmoothBlocks.restrictSupport
#print axioms BOC.SmoothBlocks.cancel
#print axioms BOC.SmoothBlocks.localValue
#print axioms BOC.SmoothBlocks.total
#print axioms BOC.SmoothBlocks.enough
