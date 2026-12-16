import Mathlib

namespace BOC.HeightPuffin

open Finset

theorem involutionBit {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (c : α) (hf : ∀ x, f (f x) = x)
    (hm : ∀ x ∈ s, f x ∈ s) (hfix : ∀ x, f x = x ↔ x = c) :
    (s.card : ZMod 2) = if c ∈ s then 1 else 0 := by
  have h : ∑ _x ∈ s.erase c, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun x _ => f x) (fun _ _ => ?_) ?_ ?_ (fun x _ => hf x)
    · decide
    · intro x hx _
      exact mt (hfix x).mp (mem_erase.mp hx).1
    · intro x hx
      obtain ⟨hne,hs⟩ := mem_erase.mp hx
      refine mem_erase.mpr ⟨?_, hm x hs⟩
      intro he
      apply hne
      calc
        x = f (f x) := (hf x).symm
        _ = f c := congrArg f he
        _ = c := (hfix c).mpr rfl
  by_cases hc : c ∈ s
  · rw [ite_eq_left hc]
    have hv := add_sum_erase s (fun _ => (1 : ZMod 2)) hc
    rw [h] at hv
    simpa using hv.symm
  · rw [ite_eq_right hc]
    rw [erase_eq_of_notMem hc] at h
    simpa using h

theorem reflectedBit {K : Type*} [Field K] [DecidableEq K] (s : Finset K)
    (w : K) (ht : (2 : K) ≠ 0) :
    ((s.filter fun x => 2*w-x ∈ s).card : ZMod 2) = if w ∈ s then 1 else 0 := by
  have hw : 2*w-w = w := by ring
  have hf : ∀ x : K, 2*w-(2*w-x) = x := by intro x; ring
  rw [involutionBit _ (fun x => 2*w-x) w hf]
  · simp [hw]
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hb, by simpa only [hf] using ha⟩
  · intro x
    constructor
    · intro hx
      apply mul_left_cancel₀ ht
      linear_combination -hx
    · rintro rfl
      exact hw

theorem shiftedBit {K : Type*} [Field K] [DecidableEq K] (s : Finset K)
    (w : K) (ht : (2 : K) ≠ 0) (hs : ∀ x : K, -x ∈ s ↔ x ∈ s) :
    ((s.filter fun x => x + 2*w ∈ s).card : ZMod 2) = if w ∈ s then 1 else 0 := by
  have he : (s.filter fun x => x + 2*w ∈ s) =
      (s.filter fun x => 2*(-w)-x ∈ s) := by
    ext x
    rw [mem_filter, mem_filter, show 2*(-w)-x = -(x+2*w) by ring, hs]
  rw [he, reflectedBit s (-w) ht]
  simp only [hs]

theorem rotation (x y : ℤ) :
    (3*x-4*y)^2 + (4*x+3*y)^2 = 25*(x^2+y^2) := by ring

theorem eigenSelect (x : ℤ) (h : x = -1 ∨ x = 0 ∨ x = 1) :
    let a := x^2+x
    let b := 2+x-x^2
    (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ a+b = 2*(1+x) := by
  rcases h with rfl|rfl|rfl <;> decide

theorem oddBlock (x y : ℤ) : 5*x + (-x-2*y)*2 = 3*x-4*y ∧
    5*y + (2*x-y)*2 = 4*x+3*y := by constructor <;> ring

theorem localWeight (d k t : ℝ) :
    k*(1+t^2)+(2*d-k)*(2*t) = 4*d*t+k*(1-t)^2 := by ring

theorem signedCounts (d a b N : ℤ) :
    N*(d+a)+(N*d-b)-2*N*d = N*a-b := by ring

theorem direction (x m n : ℝ)
    (hx : m - n/2304 ≤ x) (e : ℝ) (he : -n/2304 ≤ e) :
    -n/1152 ≤ x - m + e := by linarith

#print axioms involutionBit
#print axioms reflectedBit
#print axioms shiftedBit
#print axioms rotation
#print axioms eigenSelect
#print axioms oddBlock
#print axioms localWeight
#print axioms signedCounts
#print axioms direction

end BOC.HeightPuffin
