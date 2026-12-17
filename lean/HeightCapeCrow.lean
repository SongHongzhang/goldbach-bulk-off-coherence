import Mathlib

namespace BOC.HeightCapeCrow

theorem bound (safe cand edges both isolated tree : ℕ)
    (hs : edges+tree ≤ safe+both) (hc : 2*both+isolated ≤ cand) :
    edges+both+isolated+tree ≤ safe+cand := by omega

theorem demand (n : ℕ) :
    max 1 n=n+(if n=0 then 1 else 0) := by split <;> omega

theorem strip {R : Type*} [CommRing R] (a b c d : R) (h : a*b=1) :
    (a*d+c) - a*(b*c)=a*d := by rw [← mul_assoc,h,one_mul,add_sub_cancel_right]

theorem ringDet {R : Type*} [CommRing R] (z : R) :
    Matrix.det (!![1,-1,0; 0,1,-1; -z,0,1] : Matrix (Fin 3) (Fin 3) R) = 1-z := by
  simp [Matrix.det_fin_three]
  ring

theorem twist {R : Type*} [CommRing R] (z : R)
    (h : z^8-z^7+z^5-z^4+z^3-z+1=0) :
    (1-z)*(z^7+z^4+z^2+z) = 1 := by
  linear_combination -h

theorem collision (p n s : ℕ) (a b : ℤ)
    (ha : (p:ℤ) ∣ a) (hb : (p:ℤ) ∣ b) (hs : a+b=n+s) :
    (p:ℤ) ∣ n+s := hs ▸ dvd_add ha hb

theorem steps (p a b : ℕ) (ha : a ≤ b) (h : (2:ℕ)^b ≡ 2^a [MOD p])
    (hc : Nat.Coprime (2^a) p) :
    (2:ℕ)^(b-a) ≡ 1 [MOD p] := by
  apply Nat.ModEq.cancel_left_of_coprime hc.symm
  rw [← pow_add, Nat.add_sub_of_le ha, mul_one]
  exact h

theorem core (B A D shift : ℤ) :
    (10*B+2*(A-D))-(B-shift)=9*B+shift+2*(A-D) := by ring

#print axioms bound
#print axioms demand
#print axioms strip
#print axioms ringDet
#print axioms twist
#print axioms collision
#print axioms steps
#print axioms core

end BOC.HeightCapeCrow
