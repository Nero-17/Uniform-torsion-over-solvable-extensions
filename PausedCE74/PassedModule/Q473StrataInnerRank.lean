import Q473StrataInnerGood
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked CategoryTheory AlgebraicGeometry MvPolynomial Strat22 Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem innerStrictSize24 {K : Type} [Field K] {G C : GeometricFamily K}
    (c : Good C) (hr : 0 < (size G).1)
    (live : ∀ x : C.X, topologicalKrullDim ↥(Subtype.val ⁻¹' C.total :
      Set ↥(C.π ⁻¹' {C.π x})) < (size G).1.pred) :
    Prod.Lex (· < ·) (· < ·) (size C) (size G) := by
  obtain ⟨⟨A,r,d,bd,old⟩,e,t⟩ := c
  change A = C at e
  subst A
  have fd : ∀ b ∈ C.base, topologicalKrullDim ↥(Subtype.val ⁻¹' C.total :
      Set ↥(C.π ⁻¹' {b})) < (size G).1.pred := by
    intro b _
    by_cases hb : b ∈ Set.range C.π
    · obtain ⟨x,rfl⟩ := hb
      exact live x
    · letI : IsEmpty ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {b})) :=
        ⟨fun z => hb ⟨z.val.val,z.val.property⟩⟩
      have hdim : topologicalKrullDim ↥(Subtype.val ⁻¹' C.total : Set ↥(C.π ⁻¹' {b})) = ⊥ := by
        unfold topologicalKrullDim
        apply Order.krullDim_eq_bot_iff.mpr
        constructor
        intro Z
        obtain ⟨z,_⟩ := Z.isIrreducible.nonempty
        exact isEmptyElim z
      rw [hdim]
      exact WithBot.bot_lt_coe _
  let a : Ranked K := ⟨C,(size G).1.pred,d,bd,fd⟩
  have ta : AtlasLocal a := ⟨t.good,t.t,t.π,t.compact,t.compactBase,t.base,t.total,t.dim⟩
  exact Prod.Lex.left _ _ (lt_of_le_of_lt (least a (show a.family = C from rfl) ta).1 (Nat.pred_lt (Nat.ne_of_gt hr)))

theorem chartInnerStrict24 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (b q g : MvPolynomial (B ⊕ T) K)
    (p : Good (chartFamily E g))
    (j : (chartFamily E (q*g)).X ⟶ (chartFamily E g).X) [IsOpenImmersion j]
    (sq : j ≫ (chartFamily E g).π = (chartFamily E (q*g)).π)
    (hr : 0 < (size (chartFamily E g)).1)
    (live : let C := chartFamily (b :: E) (q*g)
            ∀ x : C.X, topologicalKrullDim ↥(Subtype.val ⁻¹' C.total :
              Set ↥(C.π ⁻¹' {C.π x})) < (size (chartFamily E g)).1.pred) :
    Prod.Lex (· < ·) (· < ·) (size (chartFamily (b :: E) (q*g))) (size (chartFamily E g)) :=
  innerStrictSize24 (G := chartFamily E g) (chartInnerGood24 E b q g p j sq) hr live

#print axioms chartInnerStrict24
end Q473Plus.Effect.FiniteProof.Strat23Support

