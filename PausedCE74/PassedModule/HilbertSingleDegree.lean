import HilbertSingleExp
import HilbertSingleGamma
import HilbertSingleMinor
namespace Q473Plus.Effect.Payload.HilbertSingle

variable {K L G : Type} [Field K] [Field L] {n d : ℕ}

noncomputable def multiplication (a : G → Exp n d → K) :
    Matrix (Fin n × G) (Exp n (d+1)) K := gamma step a

theorem multiplication_eval (a : G → Exp n d → K) (x : Fin n → K) (j : Fin n) (g : G) :
    ∑ b, multiplication a (j,g) b * monomial x b =
      x j * ∑ i, a g i * monomial x i :=
  gamma_eval step a (monomial x) (monomial x) x (monomial_step x) j g

theorem multiplication_map (f : K →+* L) (a : G → Exp n d → K) :
    multiplication (fun g i => f (a g i)) = (multiplication a).map f := by
  ext p b
  simp [multiplication, gamma, map_sum, apply_ite f]

theorem hilbert_minors_map (f : K →+* L) (a : G → Exp n d → K) (h : ℕ) :
    minors (multiplication (fun g i => f (a g i))) h ↔ minors (multiplication a) h := by
  rw [multiplication_map, minors_map]

#print axioms multiplication_eval
#print axioms hilbert_minors_map
end Q473Plus.Effect.Payload.HilbertSingle
