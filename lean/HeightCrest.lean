import Mathlib

namespace BOC.HeightCrest

open Matrix

theorem annihilate {ι : Type*} [Fintype ι] [DecidableEq ι] (M B E : Matrix ι ι ℚ)
    (he : E * M = M)
    (h0 : B * (B - M.transpose * M) = B - M.transpose * M)
    (hm : M * (B - M.transpose * M) = 0) :
    (B.det • E - M * B.adjugate * M.transpose) * M = 0 := by
  have h : M * B.adjugate * (B - M.transpose * M) = 0 := by
    set D := B - M.transpose * M
    calc
      _ = (M * B.adjugate) * (B * D) := by rw [h0]
      _ = 0 := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc M B.adjugate B, Matrix.adjugate_mul,
          Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hm, smul_zero]
  rw [Matrix.sub_mul, Matrix.smul_mul, he, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_assoc M B.adjugate B, Matrix.adjugate_mul,
    Matrix.mul_smul, Matrix.mul_one] at h
  exact h

theorem nonsingular {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℚ)
    (x : ι → ℚ) (hx : B.mulVec x = 0) (hd : B.det ≠ 0) : x = 0 := by
  have h := congrArg (Matrix.mulVec B.adjugate) hx
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact (smul_eq_zero.mp h).resolve_left hd

theorem block (t x y : ℚ) (ht : t ≠ 0) (h : t^2 * x = t * y) (hy : y=0) : x=0 := by
  rw [hy,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ht)

theorem orthogonal (a b : ℝ) (h : a+b=0) (ha : 0 ≤ a) (hb : 0 ≤ b) : a=0 ∧ b=0 := by
  constructor <;> linarith

theorem rank (c a m : ℕ) (ha : a ≤ m) :
    c + ((a-c)-(m-a))=max c (2*a-m) := by omega

theorem cost (n l s c d k : ℤ) (hl : l ≤ n) (hs : s ≤ n)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hc' : c ≤ k) (hd' : d ≤ k) :
    let w := 2*(max c (2*n-l-s)+max d (s-l))-4*(n-l)
    2*max (l-s) 0 ≤ w ∧ w ≤ 2*max (l-s) 0 + 4*k := by
  dsimp
  omega

#print axioms annihilate
#print axioms nonsingular
#print axioms block
#print axioms orthogonal
#print axioms rank
#print axioms cost

end BOC.HeightCrest
