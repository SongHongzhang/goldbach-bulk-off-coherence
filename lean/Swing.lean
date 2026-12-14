import Mathlib

noncomputable section
namespace BOC.Swing

theorem arc {x y z : ℕ} (hxy : x+y=z) (hx : 2*x < z) (hy : 2*y < z) : False := by
  omega

theorem separate {x v : ℕ} (hx : 2 ≤ x) (hv : 3 ≤ v) :
    v < x*(v-1) := by
  nlinarith [Nat.sub_add_cancel (show 1 ≤ v by omega)]

theorem smallRows {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ι → ℝ) (c d : ℝ)
    (h : ∀ i j, m i j ≤ c + if i=j then d else 0)
    (i : ι) : ∑ j, m i j ≤ (Fintype.card ι:ℝ)*c+d := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j)).trans
  simp [Finset.sum_add_distrib]

theorem pathForm {a b c r : ℝ} (hr : r^2=2) (hp : 0 < r) :
    |2*b*(a+c)| ≤ r*(a^2+b^2+c^2) := by
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hp
    nlinarith [sq_nonneg (r*b+(a+c)),sq_nonneg (a-c),
      congrArg (fun u : ℝ => u*(a^2+b^2+c^2)) hr,
      congrArg (fun u : ℝ => u*b^2) hr]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith [sq_nonneg (r*b-(a+c)),sq_nonneg (a-c),
      congrArg (fun u : ℝ => u*(a^2+b^2+c^2)) hr,
      congrArg (fun u : ℝ => u*b^2) hr]

theorem eigen {r : ℝ} (hr : r^2=2) :
    (1/2:ℝ)^2+(r/2)^2+(1/2:ℝ)^2=1 ∧ 2*(r/2)*(1/2+1/2)=r := by
  constructor <;> nlinarith

theorem project {x y T s q r : ℝ}
    (hb : x^2+y^2 ≤ T^2) (hl : 0 ≤ r) (hq : |q| ≤ r*y^2) :
    -r*T^2+2*s*x+(1+r)*x^2 ≤ 2*s*x+x^2+q ∧
    2*s*x+x^2+q ≤ r*T^2+2*s*x-(r-1)*x^2 := by
  have hz := mul_le_mul_of_nonneg_left hb hl
  obtain ⟨hu,hv⟩ := abs_le.mp hq
  constructor <;> nlinarith

theorem interior {x s k : ℝ} (hk : 0 < k) :
    2*s*x-k*x^2 ≤ s^2/k := by
  rw [le_div_iff₀ hk]
  nlinarith [sq_nonneg (s-k*x)]

theorem optimum {s k : ℝ} (hk : 0 < k) :
    2*s*(s/k)-k*(s/k)^2 = s^2/k := by
  field_simp
  ring

theorem boundary {s k x T : ℝ} (hx : x ≤ T)
    (hk : 0 ≤ k) (h : k*T ≤ s) :
    2*s*x-k*x^2 ≤ 2*s*T-k*T^2 := by
  have a : 0 ≤ 2*s-k*(T+x) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) a]

end BOC.Swing
#print axioms BOC.Swing.arc
#print axioms BOC.Swing.separate
#print axioms BOC.Swing.smallRows
#print axioms BOC.Swing.pathForm
#print axioms BOC.Swing.eigen
#print axioms BOC.Swing.project
#print axioms BOC.Swing.interior
#print axioms BOC.Swing.optimum
#print axioms BOC.Swing.boundary
