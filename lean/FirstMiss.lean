import Mathlib

namespace BOC.FirstMiss
open Finset

def loss (xs : List ℝ) : ℕ → ℝ
  | 0 => if xs = [] then 1 else 0
  | n+1 => match xs with
    | [] => 0
    | x::s => x * (loss (x::s) n + loss s n)

theorem positive (n : ℕ) (s : List ℝ) (h : ∀ x ∈ s, 0 ≤ x) : 0 ≤ loss s n := by
  induction n generalizing s with
  | zero => cases s <;> simp [loss]
  | succ n ih =>
    cases s with
    | nil => simp [loss]
    | cons x s =>
      rw [loss]
      exact mul_nonneg (h x (by simp)) (add_nonneg (ih _ h) (ih _ (fun y hy => h y (by simp [hy]))))

theorem vanish (n : ℕ) (s : List ℝ) (h : n < s.length) : loss s n = 0 := by
  induction n generalizing s with
  | zero =>
    cases s <;> simp_all [loss]
  | succ n ih =>
    cases s with
    | nil => simp at h
    | cons x s =>
      simp only [List.length_cons] at h
      rw [loss, ih (x::s) (by simp; omega), ih s (by omega)]
      ring

theorem leading (s : List ℝ) : loss s s.length = s.prod := by
  induction s with
  | nil => simp [loss]
  | cons x s ih =>
    rw [List.length_cons, loss, vanish s.length (x::s) (by simp), ih, List.prod_cons]
    ring

def sample (s : List ℝ) (n : ℕ) : ℝ :=
  (if n = 0 then 1 else 0) - (-1:ℝ)^s.length * loss s n

theorem step (x : ℝ) (s : List ℝ) (n : ℕ) :
    sample (x::s) (n+1) = x*(sample (x::s) n - sample s n) := by
  unfold sample
  rw [loss, List.length_cons, pow_succ, ite_eq_right (Nat.succ_ne_zero n)]
  ring

theorem exactLow (s : List ℝ) {n : ℕ} (h : n < s.length) :
    sample s n = if n = 0 then 1 else 0 := by simp [sample, vanish n s h]

theorem aggregate (s : List ℝ) (h : ∀ x ∈ s, 0 ≤ x)
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (m : ℕ) :
    0 ≤ ∑ n ∈ range m, c n * loss s n :=
  sum_nonneg fun n _ => mul_nonneg (hc n) (positive n s h)

theorem signed {a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (a-p)-(b+q) ≤ a-b ∧ a-b ≤ (a+p)-(b-q) := by constructor <;> linarith

end BOC.FirstMiss
#print axioms BOC.FirstMiss.positive
#print axioms BOC.FirstMiss.vanish
#print axioms BOC.FirstMiss.leading
#print axioms BOC.FirstMiss.step
#print axioms BOC.FirstMiss.exactLow
#print axioms BOC.FirstMiss.aggregate
#print axioms BOC.FirstMiss.signed
