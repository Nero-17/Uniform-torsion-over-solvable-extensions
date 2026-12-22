import Q473Plus.Effect.LinearCover
import Q473Plus.Effect.SymImageTransform
import Q473Plus.Effect.FrameMove

namespace Q473Plus.Effect.Atlas.Query
open RankTables Matrix MvPolynomial
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem symPull_cover {R I k : Type} [Field k] [Algebra k Ω] {l : ℕ}
    (c : R → k) (one : R) (hc : c one = 1)
    (a : Fin l → Formula (R ⊕ I) (Fin r)) (y : I → Ω) (j : Fin r)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    let E := equations (familyCoeff c y) (normalizedEquations (.inl one) a j)
    Ideal.span (Set.range fun i => Ideal.Quotient.mk E (symPull f (X i))) = ⊤ := by
  obtain ⟨M,hm⟩ := frameEquiv.surjective f.symm
  have mat (i k : Fin r) : f.symm (Pi.single k 1) i = M.val i k := by
    rw [← hm]
    change (M.val *ᵥ Pi.single k 1) i = _
    simp [Matrix.mulVec, dotProduct,Pi.single_apply]
  simp only [symPull,aeval_X,mat]
  exact normalized_linear_cover c one hc a y j M
end Q473Plus.Effect.Atlas.Query

