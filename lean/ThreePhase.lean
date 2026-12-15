import Mathlib

namespace BOC.ThreePhase

theorem moment {c W : ℝ} (hc : 0 < c)
    (h : (2*c - c)*W ≤ 2*c + (2*c)^2/2) : W ≤ 2*c+2 := by
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem margin {c G I L V : ℝ}
    (hc : 69/100 ≤ c) (hg : G ≤ 2*c+2+1/100)
    (hi : 124/100 ≤ I) (hu : I ≤ 13/10)
    (hv : I*c ≤ V - I*L) :
    I*(L+1/200) ≤ V-G/4 := by
  have h : (124/100)*c ≤ I*c := mul_le_mul_of_nonneg_right hi (by linarith)
  linarith

theorem spacing {V I L G : ℝ} (hi : 0 < I)
    (h : I*(L+1/200) ≤ V-G/4) :
    L+1/200 ≤ (V-G/4)/I := by
  rw [le_div_iff₀ hi, mul_comm]
  exact h

theorem triple {V I G R d : ℝ} (h : I*d = V-G/4) :
    (V-R)+2*(V-I*d)+(V-2*I*d) = G-R := by linarith

theorem perturb {V I G R d a b c : ℝ} (h : I*d = V-G/4) :
    (V-R+a)+2*(V-I*d+b)+(V-2*I*d+c)-(G-R) = a+2*b+c := by linarith

theorem trig (x : ℝ) : 2+2*Real.cos x = 4*(Real.cos (x/2))^2 := by
  have h := Real.cos_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at h
  linarith

theorem kernel (x : ℝ) : 0 ≤ 2+2*Real.cos x ∧ 2+2*Real.cos x ≤ 4 := by
  constructor
  · linarith [Real.neg_one_le_cos x]
  · linarith [Real.cos_le_one x]

theorem phase (u z : ℂ) (hz : z * star z = 1) :
    u + 2*(u*z) + u*z^2 = (u*z)*(2+z+star z) := by
  linear_combination -u * hz

theorem best {M a : ℝ} (h : 0 ≤ a-2) (g : a+2 ≤ M) : 4 ≤ M := by
  linarith

theorem fourierMean {n : ℕ} (z : ℂ) :
    (z-1) * ∑ j ∈ Finset.range n, z^j = z^n-1 := by
  rw [mul_comm]
  exact geom_sum_mul z n

theorem direction {J R S M T A B x y e : ℝ}
    (h : J = R-S-(M-T)+e) (ha : A = M-R+x) (hb : B = T-S+y) :
    J = B-A+e+x-y := by linarith

end BOC.ThreePhase

#print axioms BOC.ThreePhase.moment
#print axioms BOC.ThreePhase.margin
#print axioms BOC.ThreePhase.spacing
#print axioms BOC.ThreePhase.triple
#print axioms BOC.ThreePhase.perturb
#print axioms BOC.ThreePhase.trig
#print axioms BOC.ThreePhase.kernel
#print axioms BOC.ThreePhase.phase
#print axioms BOC.ThreePhase.best
#print axioms BOC.ThreePhase.fourierMean
#print axioms BOC.ThreePhase.direction
