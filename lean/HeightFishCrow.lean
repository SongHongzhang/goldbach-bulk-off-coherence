import Mathlib

namespace BOC.HeightFishCrow

theorem higher (x z n a : ℤ) (h : 0 < a)
    (hp : x+z=n+a) : n-z < x := by omega

theorem lower (x z n a : ℤ) (h : 0 < a)
    (hp : x+z=n-a) : x < n-z := by omega

theorem edges (v c : ℕ) (hv : 0 < v) (hc : c ≤ v) :
    v-1-min (v-1) (v-c) = c-1 := by omega

theorem cutCost (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a+b-1) = (a-1)+(b-1)+1 := by omega

theorem pair (x y : ℕ) (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    x+y-1=x*y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

theorem trim {R : Type*} [CommRing R] (a b c : R) (h : a*b=1) :
    c-a*(b*c)=0 := by rw [← mul_assoc,h,one_mul,sub_self]

theorem cofactor {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.det (!![a,b,0; 0,c,d; 0,0,d] : Matrix (Fin 3) (Fin 3) R) = a*c*d := by
  simp [Matrix.det_fin_three, mul_assoc]

theorem join (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a+b-1) + (a+b-a*b) = a+b := by
  interval_cases a <;> interval_cases b <;> decide

theorem transfer (A D k r E : ℝ) (h : k=A-D) (hE : E=r+2*k) :
    (r+2*A-E)/2=D := by linarith

#print axioms higher
#print axioms lower
#print axioms edges
#print axioms cutCost
#print axioms pair
#print axioms trim
#print axioms cofactor
#print axioms join
#print axioms transfer

end BOC.HeightFishCrow
