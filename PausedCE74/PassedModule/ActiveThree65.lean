import SearchLeaf19Ideal

namespace Q473Plus.Effect.FiniteProof.Leaf19

theorem activeThreeBound {X : Type} (B Q : X → Prop) (m n r : ℕ)
    (e₀ : {u : {x : X // B x} // Q u.val} ↪ Fin m)
    (e₁ : {u : {x : X // B x} // ¬ Q u.val} ↪ Fin n)
    (e₂ : {x : X // ¬ B x} ↪ Fin r) :
    Finite X ∧ Nat.card X ≤ (m + n) + r := by
  classical
  letI : Finite {u : {x : X // B x} // Q u.val} := Finite.of_injective e₀ e₀.injective
  letI : Finite {u : {x : X // B x} // ¬ Q u.val} := Finite.of_injective e₁ e₁.injective
  letI : Finite {x : X // ¬ B x} := Finite.of_injective e₂ e₂.injective
  let inner := (Equiv.sumCompl (fun u : {x : X // B x} => Q u.val)).symm
  letI : Finite {x : X // B x} := Finite.of_injective inner inner.injective
  let outer := (Equiv.sumCompl B).symm
  letI : Finite X := Finite.of_injective outer outer.injective
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_congr outer, Nat.card_sum, Nat.card_congr inner, Nat.card_sum]
  exact Nat.add_le_add (Nat.add_le_add
    (by simpa using Nat.card_le_card_of_injective e₀ e₀.injective)
    (by simpa using Nat.card_le_card_of_injective e₁ e₁.injective))
    (by simpa using Nat.card_le_card_of_injective e₂ e₂.injective)

variable {K Ω B I : Type} [Field K] [Field Ω] [Algebra K Ω]

abbrev activeFibre65 (y : B → Ω) (L G : List (MvPolynomial (B ⊕ I) K)) :=
  {x : I → Ω // (∀ p ∈ L, MvPolynomial.aeval (Sum.elim y x) p = 0) ∧
    MvPolynomial.aeval (Sum.elim y x) G.prod ≠ 0}

theorem activePrefixBound65 (y : B → Ω) (L G : List (MvPolynomial (B ⊕ I) K))
    (b q : MvPolynomial (B ⊕ I) K) (m n r : ℕ)
    (closed : activeFibre65 y (q :: b :: L) G ↪ Fin m)
    (inside : activeFibre65 y (b :: L) (q :: G) ↪ Fin n)
    (outside : activeFibre65 y L (b :: G) ↪ Fin r) :
    Finite (activeFibre65 y L G) ∧ Nat.card (activeFibre65 y L G) ≤ (m + n) + r := by
  apply activeThreeBound
    (fun x : activeFibre65 y L G => MvPolynomial.aeval (Sum.elim y x.val) b = 0)
    (fun x : activeFibre65 y L G => MvPolynomial.aeval (Sum.elim y x.val) q = 0) m n r
  · refine Function.Embedding.trans ?_ closed
    refine ⟨fun u => ⟨u.val.val.val, ?_⟩, ?_⟩
    · refine ⟨?_, u.val.val.property.2⟩
      simp only [List.forall_mem_cons]
      exact ⟨u.property, u.val.property, u.val.val.property.1⟩
    · intro u v h
      have hv := congrArg (fun z : activeFibre65 y (q :: b :: L) G => z.val) h
      exact Subtype.ext (Subtype.ext (Subtype.ext hv))
  · refine Function.Embedding.trans ?_ inside
    refine ⟨fun u => ⟨u.val.val.val, ?_⟩, ?_⟩
    · constructor
      · simp only [List.forall_mem_cons]
        exact ⟨u.val.property, u.val.val.property.1⟩
      · rw [List.prod_cons, map_mul]
        exact mul_ne_zero u.property u.val.val.property.2
    · intro u v h
      have hv := congrArg (fun z : activeFibre65 y (b :: L) (q :: G) => z.val) h
      exact Subtype.ext (Subtype.ext (Subtype.ext hv))
  · refine Function.Embedding.trans ?_ outside
    refine ⟨fun u => ⟨u.val.val, ?_⟩, ?_⟩
    · refine ⟨u.val.property.1, ?_⟩
      rw [List.prod_cons, map_mul]
      exact mul_ne_zero u.property u.val.property.2
    · intro u v h
      have hv := congrArg (fun z : activeFibre65 y L (b :: G) => z.val) h
      exact Subtype.ext (Subtype.ext hv)

theorem closedAvoidsOpen65 (y : B → Ω) (L G : List (MvPolynomial (B ⊕ I) K))
    (b q : MvPolynomial (B ⊕ I) K) (u : activeFibre65 y (q :: b :: L) G)
    (v : activeFibre65 y L (b :: G)) : u.val ≠ v.val := by
  intro h
  have hb : MvPolynomial.aeval (Sum.elim y v.val) b = 0 :=
    (congrArg (fun w : I → Ω => MvPolynomial.aeval (Sum.elim y w) b) h).symm.trans
      (u.property.1 b (by simp))
  apply v.property.2
  exact (map_mul (MvPolynomial.aeval (Sum.elim y v.val)) b G.prod).trans
    (by rw [hb, zero_mul])

#print axioms activeThreeBound
#print axioms activePrefixBound65
#print axioms closedAvoidsOpen65
end Q473Plus.Effect.FiniteProof.Leaf19

