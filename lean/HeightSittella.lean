import Mathlib

namespace BOC.HeightSittella

theorem mixed (P T b : ℝ) : P*T = 2*b*P+P*(T-2*b) := by ring

theorem scales (H V h : ℝ) (hH : H ≠ 0) :
    (H^3*V*h)*(H^3*V*h/H^6) = (V*h)^2 := by field_simp

theorem constant (p t b : ℝ) :
    (p-t)^2 = p^2-4*b*p+4*b^2 - 2*(p-2*b)*(t-2*b)+(t-2*b)^2 := by ring

theorem oddCount (v b : ℝ) : v/2*(2*b)^2=2*v*b^2 := by ring

theorem project (v L b : ℝ) (hv : v ≠ 0) :
    2*L^2/v-4*b*L+2*v*b^2=2*(L-v*b)^2/v := by field_simp; ring

theorem addBias (M R S k : ℝ) (h : M = S-R-S*k) :
    S-M-S*k = R := by linarith

theorem signed (a b c d : ℝ) :
    ((a-b)-(c-d))^2=(a-c)^2-2*(a-c)*(b-d)+(b-d)^2 := by ring

theorem reflected (v x : ℝ) : 2*(-x)^2/v=2*x^2/v := by ring

#print axioms mixed
#print axioms scales
#print axioms constant
#print axioms oddCount
#print axioms project
#print axioms addBias
#print axioms signed
#print axioms reflected

end BOC.HeightSittella
