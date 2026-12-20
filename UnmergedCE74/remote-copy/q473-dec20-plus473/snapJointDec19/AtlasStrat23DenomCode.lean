import AtlasStrat23Subtable
import SearchExtend19Surj

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload

theorem baseDenomCode {K β : Type} [Field K] (ι : Type)
    (enc : ℕ → K) (surj : Function.Surjective enc) (s : MvPolynomial β K) :
    ∃ q : EquationCode (β ⊕ ι),
      decodeEquation enc q = MvPolynomial.rename (Sum.inl : β → β ⊕ ι) s :=
  Extend19.encodeEquation enc surj _

theorem existsRestrictedTableFinite {K Ω β ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Finite ι] {p r : ℕ} (enc : ℕ → K) (surj : Function.Surjective enc)
    (b : β ≃ Fin p) (e : ι ≃ Fin r)
    (E G : List (EquationCode (β ⊕ ι))) (s : MvPolynomial β K)
    (dim : ∀ a : β → Ω, MvPolynomial.aeval a s ≠ 0 → Ring.KrullDimLE 0
      (MvPolynomial (Option ι) Ω ⧸ Ideal.span
        (fibre_equations (E.map (decodeEquation enc)) (G.map (decodeEquation enc)).prod a))) :
    ∃ q : EquationCode (β ⊕ ι),
      decodeEquation enc q = MvPolynomial.rename (Sum.inl : β → β ⊕ ι) s ∧
      ∀ a : Fin p → Ω,
        Finite {v : Fin r → Ω // holds id (tableQuery enc b e E (q :: G)) (Sum.elim v a)} := by
  obtain ⟨q, code⟩ := baseDenomCode ι enc surj s
  exact ⟨q, code, restrictedTableFinite enc b e E G q s code dim⟩

#print axioms baseDenomCode
#print axioms existsRestrictedTableFinite
end Q473Plus.Effect.FiniteProof.Leaf19
