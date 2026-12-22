import AtlasStrat23Denom

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload

theorem restrictedTableFinite {K Ω β ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Finite ι] {p r : ℕ} (enc : ℕ → K) (b : β ≃ Fin p) (e : ι ≃ Fin r)
    (E G : List (EquationCode (β ⊕ ι))) (q : EquationCode (β ⊕ ι))
    (s : MvPolynomial β K)
    (code : decodeEquation enc q = MvPolynomial.rename (Sum.inl : β → β ⊕ ι) s)
    (dim : ∀ a : β → Ω, MvPolynomial.aeval a s ≠ 0 → Ring.KrullDimLE 0
      (MvPolynomial (Option ι) Ω ⧸ Ideal.span
        (fibre_equations (E.map (decodeEquation enc)) (G.map (decodeEquation enc)).prod a)))
    (a : Fin p → Ω) :
    Finite {v : Fin r → Ω // holds id (tableQuery enc b e E (q :: G)) (Sum.elim v a)} := by
  let S := {v : Fin r → Ω // holds id (tableQuery enc b e E (q :: G)) (Sum.elim v a)}
  let T := {x : ι → Ω //
    (∀ u ∈ E.map (decodeEquation enc), MvPolynomial.aeval (Sum.elim (a ∘ b) x) u = 0) ∧
    MvPolynomial.aeval (Sum.elim (a ∘ b) x) (G.map (decodeEquation enc)).prod ≠ 0}
  by_cases hs : MvPolynomial.aeval (a ∘ b) s ≠ 0
  · haveI : Finite T := finite_open_fibre _ _ (a ∘ b) (dim _ hs)
    let f : S → T := fun v => ⟨v.val ∘ e,by
      have h := (tableQuery_spec enc b e E (q :: G) a v.val).mp v.property
      refine ⟨h.1,eval_product_ne _ _ ?_⟩
      intro u hu
      exact h.2 u (List.mem_cons_of_mem _ hu)⟩
    apply Finite.of_injective f
    intro v w eq
    apply Subtype.ext
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun (congrArg Subtype.val eq) j
  · haveI : IsEmpty S := by
      constructor
      intro v
      have h := (tableQuery_spec enc b e E (q :: G) a v.val).mp v.property
      exact hs (tableDenomRestricted enc G q s code (a ∘ b) (v.val ∘ e)
        (eval_product_ne _ _ h.2))
    change Finite S
    infer_instance

#print axioms restrictedTableFinite
end Q473Plus.Effect.FiniteProof.Leaf19
