import SearchLeaf19Table

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19
variable {I β ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p r : ℕ}

theorem eval_product_ne (x : I → Ω) (G : List (MvPolynomial I K))
    (h : ∀ q ∈ G, MvPolynomial.aeval x q ≠ 0) :
    MvPolynomial.aeval x G.prod ≠ 0 := by
  induction G with
  | nil => simp
  | cons q L ih =>
    rw [List.prod_cons,map_mul]
    exact mul_ne_zero (h q (by simp)) (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem table_finite [Finite ι] (enc : ℕ → K) (b : β ≃ Fin p) (e : ι ≃ Fin r)
    (E G : List (EquationCode (β ⊕ ι)))
    (dim : ∀ a : β → Ω, Ring.KrullDimLE 0
      (MvPolynomial (Option ι) Ω ⧸ Ideal.span
        (fibre_equations (E.map (decodeEquation enc)) (G.map (decodeEquation enc)).prod a)))
    (a : Fin p → Ω) :
    Finite {v : Fin r → Ω // holds id (tableQuery enc b e E G) (Sum.elim v a)} := by
  let S := {v : Fin r → Ω // holds id (tableQuery enc b e E G) (Sum.elim v a)}
  let T := {x : ι → Ω //
    (∀ q ∈ E.map (decodeEquation enc), MvPolynomial.aeval (Sum.elim (a ∘ b) x) q = 0) ∧
    MvPolynomial.aeval (Sum.elim (a ∘ b) x) (G.map (decodeEquation enc)).prod ≠ 0}
  haveI : Finite T := finite_open_fibre _ _ (a ∘ b) (dim _)
  let f : S → T := fun v => ⟨v.val ∘ e,by
    have h := (tableQuery_spec enc b e E G a v.val).mp v.property
    exact ⟨h.1,eval_product_ne _ _ h.2⟩⟩
  apply Finite.of_injective f
  intro v w eq
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun (congrArg Subtype.val eq) j

#print axioms table_finite
end Q473Plus.Effect.FiniteProof.Leaf19
