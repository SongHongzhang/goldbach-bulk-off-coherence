import Mathlib

namespace BOC.HeightLattice

theorem backsolve {m : ℕ} (x a : Fin m → ℤ) (p : ℤ)
    (h : ∀ i, p ∣ x i + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), a j*x j) :
    ∀ i, p ∣ x i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : p ∣ ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i), a j*x j :=
      Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (ih j (Finset.mem_filter.mp hj).2) _
    simpa using dvd_sub (h i) e

theorem liftStep {p u x y : ℤ} {k : ℕ} (hu : IsCoprime u p)
    (h : p^(k+1) ∣ u*x+y) (g : p^(k+1) ∣ y) :
    p^(k+1) ∣ x := by
  have d : p^(k+1) ∣ u*x := by simpa using dvd_sub h g
  exact hu.symm.pow_left.dvd_of_dvd_mul_left d

theorem residue {p u a b : ℤ} (hu : IsCoprime p u) (ha : ¬p ∣ a)
    (hb : p ∣ b) : ¬p ∣ u*a+b := by
  intro h
  apply ha
  apply hu.dvd_of_dvd_mul_left
  simpa using dvd_sub h hb

theorem headGcd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (p : ℕ) (i : ι) (hi : i ∈ s) (h : ∀ j ∈ s, p ∣ f j) :
    p ∣ s.gcd f ∧ s.gcd f ∣ f i :=
  ⟨Finset.dvd_gcd h, Finset.gcd_dvd hi⟩

theorem budget {P Q X Y m : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hx : P ≤ X) (hy : Q ≤ Y) (x : X ≤ P*m) (y : Y ≤ Q*m) :
    Y*P ≤ m*(X*Q) ∧ X*Q ≤ m*(Y*P) := by
  constructor
  · calc Y*P ≤ Y*X := mul_le_mul_of_nonneg_left hx (by linarith)
         _ ≤ Q*m*X := mul_le_mul_of_nonneg_right y (by linarith)
         _ = _ := by ring
  · calc X*Q ≤ X*Y := mul_le_mul_of_nonneg_left hy (by linarith)
         _ ≤ P*m*Y := mul_le_mul_of_nonneg_right x (by linarith)
         _ = _ := by ring

theorem reduce (a D : ℤ) (h : 0 < D) :
    ∃ k : ℤ, 0 ≤ a+k*D ∧ a+k*D < D := by
  refine ⟨-(a/D), ?_⟩
  rw [show a+ -(a/D)*D = a%D by linarith [Int.emod_add_mul_ediv a D]]
  exact ⟨Int.emod_nonneg a h.ne', Int.emod_lt_of_pos a h⟩

theorem tailBound {k e m s a : ℕ} (ha : a ≤ m) (hs : 2*m ≤ s)
    (hu : k ≤ e+a) (hb : min k (s-a+1) ≤ e) : k ≤ 2*e := by
  omega

theorem lastTerm {p a : ℤ} {s k : ℕ} (c u : ℕ → ℤ)
    (h : ∀ i ∈ Finset.range s, p^k ∣ u i)
    (g : a = ∑ i ∈ Finset.range (s+1), p^i*c i*u i) :
    p^(min k s) ∣ a := by
  rw [g, Finset.sum_range_succ]
  refine dvd_add (Finset.dvd_sum fun i hi => ?_) ?_
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow p (min_le_left k s)).trans (h i hi)) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p (min_le_right k s)) _) _

theorem precision {a d : ℕ} (p : ℤ) (x : ℕ → ℤ)
    (step : ∀ i j : ℕ, 1 ≤ j → j ≤ a → i+a < d →
      (∀ l : ℕ, 0 < l → l < j → p^(j-l) ∣ x (i+l)) → p^j ∣ x i)
    (j : ℕ) (hj : 1 ≤ j) (ha : j ≤ a) (i : ℕ) (hi : i+a+j ≤ d) :
    p^j ∣ x i := by
  induction j using Nat.strong_induction_on generalizing i with
  | ind j ih =>
    apply step i j hj ha (by omega)
    intro l hl hs
    exact ih (j-l) (by omega) (by omega) (by omega) (i+l) (by omega)

theorem edge :
    (25:ℤ)*6 = 25*5+10*0+25 ∧
    (25:ℤ)*4 = 25*2+10*5+0 ∧
    (25:ℤ)*1 = 25*0+10*2+5 ∧
    Nat.gcd 25 (Nat.gcd 0 5) = 5 ∧ Nat.gcd 25 (Nat.gcd 10 6) = 1 := by
  decide

#print axioms backsolve
#print axioms liftStep
#print axioms residue
#print axioms headGcd
#print axioms budget
#print axioms reduce
#print axioms tailBound
#print axioms lastTerm
#print axioms precision
#print axioms edge
end BOC.HeightLattice
