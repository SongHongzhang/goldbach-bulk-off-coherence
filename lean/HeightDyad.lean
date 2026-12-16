import Mathlib

namespace BOC.HeightDyad

theorem roundAtom (x y : ℝ) :
    |((⌊y⌋ : ℝ) - ⌊x⌋) - (y-x)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.floor_le y,
    Int.lt_floor_add_one x, Int.lt_floor_add_one y]

theorem roundGap (p a e : ℝ) (hp : p ≤ 1/4) (ha : |a-p| ≤ e)
    (he : e < 1/12) : a < 1/3 := by
  linarith [(abs_le.mp ha).2]

theorem minorBound (q b s k : ℕ) (hq : 2*b+4 ≤ q) (hs : 0 < s)
    (h : q*s ≤ s+(q+b)*k) : 2*s < 3*k := by
  by_contra! hle
  nlinarith [Nat.mul_le_mul_right s hq, Nat.mul_le_mul_left (q+b) hle]

theorem equalCase {V : Type*} [AddCommGroup V] (B Z G : V → V)
    (h : ∀ v, B v = Z v + G v)
    (hi : Function.Injective (fun v => v - G v)) :
    Set.InjOn Z {v | B v = v} := by
  intro v hv w hw hvw
  apply hi
  change v - G v = w - G w
  change B v = v at hv
  change B w = w at hw
  exact (sub_eq_of_eq_add (hv.symm.trans (h v))).trans
    (hvw.trans (sub_eq_of_eq_add (hw.symm.trans (h w))).symm)

def threshold (r : ℕ) := min ((r+1)/2) (2*(r/2+1)/3+1)

theorem lower (r s k : ℕ) (hs : r ≤ 2*s)
    (ht : r = 2*s → s ≤ k) (hu : r < 2*s → 2*s < 3*k) :
    threshold r ≤ k := by
  unfold threshold
  by_cases h : r = 2*s
  · specialize ht h
    omega
  specialize hu (by omega)
  omega

theorem sufficient (r : ℕ) (hr : 0 < r) : r < 3 * threshold r := by
  unfold threshold
  omega

theorem size (t c : ℕ) (hc : c ≤ 2) :
    2 * (3*t+1+c) / 3 + 1 = 2*t+1+c := by omega

theorem factor (x y z C U N : ℚ) (hn : N ≠ 0) :
    N^2*C*(x-y/N) + N*C*(y-z/N) + (U+C)*z = U*z + N^2*C*x := by
  field_simp
  ring

theorem energy (m N A : ℝ) (hm : 1 ≤ m) (ha : 8*m ≤ A^2)
    (han : A^2 ≤ N^2) :
    2*(m-1)/N^2 + m/(A^2-1) < 1/2 := by
  have h1 : 2*(m-1)/N^2 < 1/4 := by
    rw [div_lt_iff₀ (by linarith : 0 < N^2)]
    linarith
  have h2 : m/(A^2-1) < 1/4 := by
    rw [div_lt_iff₀ (by linarith : 0 < A^2-1)]
    linarith
  linarith

theorem padding (r : ℕ) (e : ℝ) (he : e < 1/2) :
    (r:ℝ) - ((↑(r/2) : ℝ)+1) + e < r/2 := by
  have h : (r:ℝ) ≤ 2 * (↑(r/2) : ℝ) + 1 := by exact_mod_cast (show r ≤ 2*(r/2)+1 by omega)
  linarith

#print axioms roundAtom
#print axioms roundGap
#print axioms minorBound
#print axioms equalCase
#print axioms lower
#print axioms sufficient
#print axioms size
#print axioms factor
#print axioms energy
#print axioms padding

end BOC.HeightDyad
