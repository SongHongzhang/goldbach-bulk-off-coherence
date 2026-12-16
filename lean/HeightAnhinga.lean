import Mathlib
namespace BOC.HeightAnhinga
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem short {p r D : ℕ} (hp : p.Prime) (h : D < p)
    (hr : 0 < r) (e : r ≤ D) :
    ((p*r).divisors.filter fun d => d ≤ D) = r.divisors := by
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨g,k⟩,l⟩
    have hd := Nat.pos_of_dvd_of_pos g (Nat.pos_of_ne_zero k)
    have a := Nat.coprime_of_lt_prime hd.ne' (lt_of_le_of_lt l h) hp
    exact ⟨a.symm.dvd_of_dvd_mul_left g,hr.ne'⟩
  · rintro ⟨g,_⟩
    exact ⟨⟨g.trans (dvd_mul_left r p), (mul_pos hp.pos hr).ne'⟩,
      le_trans (Nat.le_of_dvd hr g) e⟩

theorem mask {p r D : ℕ} (hp : p.Prime) (h : D < p)
    (hr : 0 < r) (e : r ≤ D) :
    ∑ d ∈ ((p*r).divisors.filter fun d => d ≤ D), μ d =
      if r=1 then (1:ℤ) else 0 := by
  rw [short hp h hr e, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

theorem cofactor {p r D n : ℕ} (a : n < p*D) (b : p*r ≤ n) : r < D := by
  by_contra! k
  exact (not_lt.mpr (Nat.mul_le_mul_left p k)) (lt_of_le_of_lt b a)

theorem cancel {p d : ℕ} (hp : p.Prime) (h : p.Coprime d) :
    μ d + μ (p*d) = (0:ℤ) := by
  rw [isMultiplicative_moebius.map_mul_of_coprime h, moebius_apply_prime hp]
  ring

theorem shared {v x d p : ℕ} (h : d.Coprime p) :
    (d ∣ v-x ∧ p ∣ v-x) ↔ d*p ∣ v-x :=
  ⟨fun a => h.mul_dvd_of_dvd_of_dvd a.1 a.2,
   fun a => ⟨(dvd_mul_right d p).trans a,(dvd_mul_left p d).trans a⟩⟩

theorem moved (v x p : ℤ) : p ∣ v-2*p-x ↔ p ∣ v-x := by
  constructor
  · intro k
    convert dvd_add k (dvd_mul_left p 2) using 1
    ring
  · intro k
    convert dvd_sub k (dvd_mul_left p 2) using 1
    ring

theorem primeFactor (p : ℝ) (hp : 2 ≤ p) :
    (1-1/(p-1))/(1-1/p)=1-1/(p-1)^2 := by
  have h : 0 < p-1 := by linarith
  have g : 0 < p := by linarith
  field_simp
  ring

theorem fromError (a b e f s c : ℝ)
    (h : e-f ≤ a-b-s*c) : s*c ≤ (a-e)-(b-f) := by linarith

#print axioms short
#print axioms mask
#print axioms cofactor
#print axioms cancel
#print axioms shared
#print axioms moved
#print axioms primeFactor
#print axioms fromError
end BOC.HeightAnhinga
