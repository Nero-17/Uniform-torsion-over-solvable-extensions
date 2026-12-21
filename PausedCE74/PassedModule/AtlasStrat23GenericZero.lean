import SearchLeaf19Ready

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Payload

theorem tableFiniteOnOpen {K Ω β ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Finite ι] {p r : ℕ} (enc : ℕ → K) (b : β ≃ Fin p) (e : ι ≃ Fin r)
    (E G : List (EquationCode (β ⊕ ι))) (U : (β → Ω) → Prop)
    (dim : ∀ a : β → Ω, U a → Ring.KrullDimLE 0
      (MvPolynomial (Option ι) Ω ⧸ Ideal.span
        (fibre_equations (E.map (decodeEquation enc)) (G.map (decodeEquation enc)).prod a)))
    (restricted : ∀ (a : β → Ω) (x : ι → Ω),
      MvPolynomial.aeval (Sum.elim a x) (G.map (decodeEquation enc)).prod ≠ 0 → U a)
    (a : Fin p → Ω) :
    Finite {v : Fin r → Ω // holds id (tableQuery enc b e E G) (Sum.elim v a)} := by
  let S := {v : Fin r → Ω // holds id (tableQuery enc b e E G) (Sum.elim v a)}
  let T := {x : ι → Ω //
    (∀ q ∈ E.map (decodeEquation enc), MvPolynomial.aeval (Sum.elim (a ∘ b) x) q = 0) ∧
    MvPolynomial.aeval (Sum.elim (a ∘ b) x) (G.map (decodeEquation enc)).prod ≠ 0}
  haveI : Finite T := by
    by_cases h : U (a ∘ b)
    · exact finite_open_fibre _ _ (a ∘ b) (dim _ h)
    · letI : IsEmpty T := ⟨fun x => h (restricted _ x.val x.property.2)⟩
      infer_instance
  let f : S → T := fun v => ⟨v.val ∘ e,by
    have h := (tableQuery_spec enc b e E G a v.val).mp v.property
    exact ⟨h.1,eval_product_ne _ _ h.2⟩⟩
  apply Finite.of_injective f
  intro v w eq
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun (congrArg Subtype.val eq) j

#print axioms tableFiniteOnOpen
end Q473Plus.Effect.FiniteProof.Leaf19
