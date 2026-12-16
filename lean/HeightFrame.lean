import Mathlib

namespace BOC.HeightFrame
open Finset
variable {ι : Type*} [Fintype ι]

def turn (t : ℚ) (x : ι → ℚ) (i : ι) : ℚ := x i + t * ∑ j, x j

theorem fixed (t : ℚ) (x : ι → ℚ) (hx : ∑ i, x i = 0) : turn t x = x := by
  funext i
  simp [turn, hx]

theorem onAxis (a t B : ℚ) (hb : (Fintype.card ι : ℚ) = B)
    (x : ι → ℚ) (hx : ∑ i, x i = 0) (i : ι) :
    turn t (fun j => a+x j) i = (1+B*t)*a + x i := by
  simp [turn, sum_add_distrib, hx, hb]
  ring

theorem combine (s t B : ℚ) (hb : (Fintype.card ι : ℚ) = B)
    (x : ι → ℚ) : turn s (turn t x) = turn (s+t+B*s*t) x := by
  funext i
  simp [turn, sum_add_distrib, hb]
  ring

theorem back (a u B : ℚ) (ha : a ≠ 0) (hu : u ≠ 0) (hb : B ≠ 0) :
    (a-u)/(B*u)+(u-a)/(B*a)+B*((a-u)/(B*u))*((u-a)/(B*a)) = 0 := by
  field_simp
  ring

theorem residue (B a u t : ℤ) (h : B*a*t = u-a) :
    u = (1+B*t)*a := by linear_combination -h

theorem oddlift (x : ℤ) : Odd (2*x-1) := by
  exact ⟨x-1, by ring⟩

theorem switch (N K : ℤ) : -(2*(N+K)-1)-(2*(N-K)-1) = 2-4*N := by ring

theorem switchEven (N K : ℤ) : -(2*N+(2*K+1))-(2*N-(2*K+1)) = -4*N := by ring

theorem block (B q a r t : ℤ) (h : a = q*(r+B*t)) :
    B*q ∣ q*r-a := by
  refine ⟨-t, ?_⟩
  rw [h]
  ring

theorem basicMinor (a w t m : ℤ) :
    a*m+(w-t*m)=(a-t)*m+w := by ring

theorem short (g B N r : ℝ) (hg : 0 ≤ g) (hr : r ≤ B)
    (h : B*g < N/64) : g*r < N/64 := by nlinarith

#print axioms fixed
#print axioms onAxis
#print axioms combine
#print axioms back
#print axioms residue
#print axioms oddlift
#print axioms switch
#print axioms switchEven
#print axioms block
#print axioms basicMinor
#print axioms short

end BOC.HeightFrame
