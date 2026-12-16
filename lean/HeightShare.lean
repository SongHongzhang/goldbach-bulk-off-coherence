import Mathlib

namespace BOC.HeightShare

def f (p : ℝ) := 3*p^2-2*p^3

theorem secant (p q : ℝ) :
    f q - f p = (q-p) * (3/2 - ((p-q)^2 + 3*(p+q-1)^2)/2) := by
  unfold f
  ring

theorem step (p q : ℝ) (h : p ≤ q) :
    f q - f p ≤ (3/2)*(q-p) := by
  rw [secant]
  rw [mul_comm (q-p)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
  nlinarith [sq_nonneg (p-q), sq_nonneg (p+q-1)]

theorem mono (p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1) (h : p ≤ q) :
    f p ≤ f q := by
  have h1 : 0 ≤ (q-p) * (2*p*(1-p)+2*q*(1-q)+(p+q-2*p*q)) := by
    have he : p+q-2*p*q = p*(1-q)+q*(1-p) := by ring
    rw [he]
    have hp' : 0 ≤ 1-p := by linarith
    have hq' : 0 ≤ 1-q := by linarith
    have hh : 0 ≤ q := by linarith
    have hd : 0 ≤ q-p := by linarith
    positivity
  unfold f
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (mul_nonneg hp (sub_nonneg.mpr hq))
      (mul_nonneg (hp.trans h) (sub_nonneg.mpr (h.trans hq))))]

theorem spread (x y : ℕ → ℝ) (h : ∀ i, x i ≤ y i)
    (hx : ∀ i, x (i+1) = f (x i)) (hy : ∀ i, y (i+1) = f (y i)) (d : ℕ) :
    y d - x d ≤ (3/2)^d * (y 0 - x 0) := by
  induction d with
  | zero => simp
  | succ i ih =>
    rw [hx, hy, pow_succ', mul_assoc]
    exact (step _ _ (h i)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem jump (a b j k : ℝ) :
    (b + (a-b)*(1-1)*(1-j) - (b+(a-b)*(1-0)*(1-j)))*k =
    (b-a)*(1-j)*k := by ring

theorem roots (n a b : ℤ) (hn : 0 < n) (ha : 0 < n+a)
    (hb : 0 < n+b) (hv : 0 < n+a+b) (ha' : a ≠ 0) (hb' : b ≠ 0) :
    [0,n,-a,n+b].Nodup := by
  simp [List.nodup_cons]
  omega

theorem cost (T p e u : ℝ) (hp : 0 ≤ p) (he : T*p ≤ e)
    (hu : u ≤ 6912*T) : u*p ≤ 6912*e := by
  nlinarith [mul_le_mul_of_nonneg_right hu hp]

theorem same (a b x y : ℕ) (h : a.Coprime b) (e : a*x = b*y)
    (hx : ∀ d, d ∣ x → d ≤ b → d = 1)
    (hy : ∀ d, d ∣ y → d ≤ a → d = 1) : x = y := by
  have ha := hy a (h.dvd_of_dvd_mul_left (show a ∣ b*y by rw [← e]; exact dvd_mul_right _ _)) le_rfl
  have hb := hx b (h.symm.dvd_of_dvd_mul_left (show b ∣ a*x by rw [e]; exact dvd_mul_right _ _)) le_rfl
  simpa [ha,hb] using e

#print axioms secant
#print axioms step
#print axioms mono
#print axioms spread
#print axioms jump
#print axioms roots
#print axioms cost
#print axioms same

end BOC.HeightShare
