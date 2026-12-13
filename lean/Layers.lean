import Mathlib

noncomputable section
namespace BOC.Layers

/-- Coordinates in units of the divisor cutoff exponent. -/
def ramp (s : ℝ) : ℝ := max (1 - s) 0

def g (s : ℝ) : ℝ := ramp s * (3 + 2 * ramp s) / 5

def triple (s t : ℝ) : ℝ := 1 - g s - g t + g (s + t)

theorem ramp_anti : Antitone ramp :=
  fun _ _ h => max_le_max (sub_le_sub_left h _) le_rfl

theorem g_anti : Antitone g := by
  intro s t h
  have h₁ : ramp t ≤ ramp s := ramp_anti h
  have h₂ : 0 ≤ ramp t := le_max_right _ _
  unfold g
  exact div_le_div_of_nonneg_right (mul_le_mul h₁ (by linarith)
    (by linarith) (by linarith)) (by norm_num)

theorem drop (s t : ℝ) (h : 0 ≤ t) :
    g s - g (s + t) =
      min t (ramp s) * (3 + 2 * ramp s + 2 * ramp (s + t)) / 5 := by
  have e : min t (ramp s) = ramp s - ramp (s + t) := by
    unfold ramp
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [e]
  unfold g
  ring

theorem triple_mono {s S t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsS : s ≤ S) (htT : t ≤ T) : triple s t ≤ triple S T := by
  have one {x y z : ℝ} (hz : 0 ≤ z) (hxy : x ≤ y) :
      triple x z ≤ triple y z := by
    have a : ramp y ≤ ramp x := ramp_anti hxy
    have b : ramp (y + z) ≤ ramp (x + z) := ramp_anti (by linarith)
    have c : 0 ≤ ramp y := le_max_right _ _
    have d : 0 ≤ ramp (y + z) := le_max_right _ _
    have f : g y - g (y + z) ≤ g x - g (x + z) := by
      rw [drop _ _ hz, drop _ _ hz]
      have e := min_le_min (le_refl z) a
      exact div_le_div_of_nonneg_right (mul_le_mul e (by linarith)
        (by linarith) (le_min hz (c.trans a))) (by norm_num)
    unfold triple
    linarith
  have symm (x y : ℝ) : triple x y = triple y x := by
    unfold triple
    rw [add_comm x y]
    ring
  refine le_trans (one ht hsS) ?_
  rw [symm S t, symm S T]
  exact one (hs.trans hsS) htT

theorem triple_bounds {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ triple s t ∧ triple s t ≤ 1 := by
  have e : triple 0 0 = 0 := by norm_num [triple, g, ramp]
  have a : 0 ≤ ramp t := le_max_right _ _
  have b : 0 ≤ g t := by unfold g; positivity
  have c : g (s + t) ≤ g s := g_anti (by linarith)
  exact ⟨e ▸ triple_mono le_rfl le_rfl hs ht, by unfold triple; linarith⟩

/-- The two unused pieces still cover the prime-prime contribution. -/
theorem complement {v w A B p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : A + p ≤ v) (hb : B + q ≤ w) :
    p * q + A * w + v * B - v * w ≤ A * B := by
  have h := mul_le_mul (show p ≤ v - A by linarith)
    (show q ≤ w - B by linarith) hq (by linarith)
  linarith

theorem margin {b c : ℝ} (hb : 1723 / 1000 ≤ b) (hc : 832 / 1000 ≤ c) :
    let a : ℝ := (1 + (2 / 5) ^ 2 / 3) / (2499 / 10000)
    1 / 4 < a * (2 * b + c - a) := by
  dsimp
  linarith

end BOC.Layers

#print axioms BOC.Layers.ramp_anti
#print axioms BOC.Layers.g_anti
#print axioms BOC.Layers.drop
#print axioms BOC.Layers.triple_mono
#print axioms BOC.Layers.triple_bounds
#print axioms BOC.Layers.complement
#print axioms BOC.Layers.margin
