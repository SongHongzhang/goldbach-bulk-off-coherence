import Mathlib
namespace BOC.HeightSmew

open Finset ArithmeticFunction

def vec (a : ZMod 4) : ℤ := if a = 0 then 1 else if a = 2 then -1 else 0
def hit (a : ZMod 3) : ℤ := if a = 0 then 1 else 0

theorem correlate (a b : Bool) :
    (∑ k : ZMod 4, vec k * vec (k + a.toNat + b.toNat)) =
      if a = b then (if a then -2 else 2) else 0 := by
  revert a b
  decide

theorem reject (a b : Bool) :
    (∑ k : ZMod 3, hit k * hit (k + a.toNat + b.toNat)) =
      if a || b then 0 else 1 := by
  revert a b
  decide

theorem scaled (d u v m t : ℕ) :
    d*(u+v)=d*m+d*t ∧ 0 < d ↔ u+v=m+t ∧ 0 < d := by
  rw [← Nat.mul_add]
  constructor
  · rintro ⟨h, hd⟩
    exact ⟨Nat.eq_of_mul_eq_mul_left hd h,hd⟩
  rintro ⟨h, hd⟩
  exact ⟨congrArg (d * ·) h,hd⟩

def transform (G : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ x ∈ m.divisorsAntidiagonal, (moebius x.1 : ℝ) * G x.2

theorem recover (G : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ m.divisors, transform G j = G m :=
  (sum_eq_iff_sum_mul_moebius_eq (f := transform G) (g := G)).mpr
    (fun _ _ => rfl) m hm

theorem budget (a : ℝ) (m : ℕ) :
    ∑ j ∈ m.divisors, a * (Nat.totient j : ℝ) = a * m := by
  rw [← mul_sum]
  congr 1
  exact_mod_cast Nat.sum_totient m

theorem transfer (G e : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (a : ℝ)
    (h : ∀ j ∈ m.divisors, -(a * (Nat.totient j : ℝ)) - e j ≤ transform G j) :
    -(a * m) - ∑ j ∈ m.divisors, e j ≤ G m := by
  have t := sum_le_sum h
  rwa [sum_sub_distrib, sum_neg_distrib, budget, recover G m hm] at t

theorem truncation {ι : Type*} (s : Finset ι) (x y w : ι → ℝ)
    (M : ℝ) (hw : ∀ i ∈ s, |w i| ≤ 1) (h : ∀ i ∈ s, |x i-y i| ≤ M) :
    |(∑ i ∈ s, w i*x i) - ∑ i ∈ s, w i*y i| ≤ s.card * M := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, M := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw i hi)).trans (h i hi)
    _ = _ := by simp

theorem absorb (x n e : ℝ) (h : -n/2304-e ≤ x) (he : e ≤ n/2304) :
    -n/1152 ≤ x := by linarith

#print axioms correlate
#print axioms reject
#print axioms scaled
#print axioms recover
#print axioms budget
#print axioms transfer
#print axioms truncation
#print axioms absorb
end BOC.HeightSmew
