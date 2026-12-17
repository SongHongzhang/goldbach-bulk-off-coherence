import Mathlib

namespace BOC.HeightKakapo

theorem full (s a v : ℝ) :
    (s*v/2)/2 - (s-a)*v/2 = (2*a-s)*v/4 := by ring

theorem corrected (w u d t e g : ℝ) (hg : g = w-u-t/2-e) :
    w+d-2*g = 2*u-w+d+t+2*e := by rw [hg]; ring

theorem budget (w u d t e g : ℝ) (hg : g = w-u-t/2-e) :
    (w+d)/2-g = u-w/2+d/2+t/2+e := by rw [hg]; ring

theorem margin (s a v b e g δ : ℝ)
    (hb : |b-(s-a)*v/2| ≤ δ) (hg : |g-s*v/4| ≤ δ) (he : |e| ≤ δ) :
    |(b-e-g)-(s-2*a)*v/4| ≤ 3*δ := by
  rw [abs_le] at *
  constructor <;> linarith

theorem fails (b g e q δ : ℝ) (h : |b-e-g-q| ≤ 3*δ) (hq : 4*δ < q)
    (_hs : 0 ≤ δ) : g < b-e := by
  rw [abs_le] at h
  linarith

theorem extra (b e g c q k : ℝ) (h : q ≤ b-e-g) (hc : c ≤ g+k)
    (ht : b-e ≤ c) : q ≤ k := by linarith

theorem width (a s v : ℝ) : s*v/2- (s-a)*v = (a-s/2)*v := by ring

#print axioms full
#print axioms corrected
#print axioms budget
#print axioms margin
#print axioms fails
#print axioms extra
#print axioms width

end BOC.HeightKakapo
