import Mathlib

namespace BOC.HeightJump

theorem chooseStep (L a b : ℤ) (h : a ≤ b) (h' : b ≤ a+1) :
    ¬ 3 ∣ 2*L-a ∨ ¬ 3 ∣ 2*(L+1)-b := by omega

theorem only (p t n h : ℤ) (hp : 0 < p) (ht : 0 ≤ t)
    (hs : 2*p ≤ n) (hl : n+h < 5*p) (ho : t%2=1)
    (h1 : n < 2*(t*p)) (h2 : t*p ≤ n+h) : t=3 := by
  by_cases a : t < 3
  · have : t=1 := by omega
    subst t
    omega
  by_cases b : 5 ≤ t
  · have := mul_le_mul_of_nonneg_right b hp.le
    linarith
  omega

theorem inverse (p : ℤ) (hp : ¬ 3 ∣ p) :
    (p % 3 = 1 ∧ 3 ∣ 1+2*p) ∨ (p % 3 = 2 ∧ 3 ∣ 1+p) := by
  rcases (show p%3=1 ∨ p%3=2 by omega) with h|h
  · exact Or.inl ⟨h, 1+2*(p/3), by omega⟩
  · exact Or.inr ⟨h, 1+p/3, by omega⟩

theorem flip (d : ℤ) (h : ¬ 3 ∣ d) :
    ((-d)%3 = 1 ∧ (-2*d)%3 = 2) ∨ ((-d)%3 = 2 ∧ (-2*d)%3 = 1) := by
  rw [show -2*d = 2*(-d) by ring, Int.mul_emod]
  rcases (show (-d)%3=1 ∨ (-d)%3=2 by
    by_contra hn
    apply h
    exact ⟨-((-d)/3),by omega⟩) with he|he <;> rw [he] <;> norm_num

theorem localPart (p d k a : ℝ) (hp : 0 < p) (ha : 3*a=1+k*p) :
    -d*a/p = -k*d/3-d/(3*p) := by
  field_simp
  nlinarith [congrArg (fun x : ℝ => d*x) ha]

theorem pairing (p d k a : ℝ) (hp : 0 < p) (ha : 3*a=1+k*p) :
    -d*a/p + k*d/3 = -d/(3*p) := by rw [localPart p d k a hp ha]; ring

theorem prefixGap (x y t : ℝ) (h : 2*t ≤ |y-x|) : t ≤ |x| ∨ t ≤ |y| := by
  by_contra! hh
  linarith [abs_sub y x, hh.1, hh.2]

theorem density (s u v c : ℝ) (hu : 0 < u) (hs : u ≤ s) (hc : 0 < c)
    (h : s^2 ≤ v*c) : u^2/c ≤ v := by
  rw [div_le_iff₀ hc]
  nlinarith

#print axioms chooseStep
#print axioms only
#print axioms inverse
#print axioms flip
#print axioms localPart
#print axioms pairing
#print axioms prefixGap
#print axioms density
end BOC.HeightJump
