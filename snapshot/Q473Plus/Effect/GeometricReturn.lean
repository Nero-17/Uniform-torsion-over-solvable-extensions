import Q473Plus.Effect.RationalLift
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] (π : X ⟶ Spec (CommRingCat.of K))

theorem geometric_return (ext : NormalizedExtension) (α : K) (q : EqPatch)
    (p : Packet) (N : ℤ) (out : Cut) (Z : Set X) (proper : Z ≠ Set.univ)
    (outside : ∀ (L : Type) [Field L] [Algebra K L] (x : Spec (CommRingCat.of L) ⟶ X),
      x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
      x (IsLocalRing.closedPoint L) ∉ Z →
      ∃ xs, holds q (algebraMap K L α) xs ∧ eval (algebraMap K L α) xs out.2 ≠ 0)
    (P Q : (Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X) → Fibre (AlgebraicClosure K))
    (chart : ∀ xs : List K, holds q α xs → eval α xs out.2 ≠ 0 →
      ∃ x : Spec (CommRingCat.of K) ⟶ X, x ≫ π = 𝟙 _ ∧ x (IsLocalRing.closedPoint K) ∉ Z ∧
        let f := algebraMap K (AlgebraicClosure K)
        let y := Spec.map (CommRingCat.ofHom f) ≫ x
        recipeEval (f α) (xs.map f) p.1.1 ⊆ fibreLists (L := AlgebraicClosure K) (P y).s ∧
        recipeEval (f α) (xs.map f) p.1.2 ⊆ fibreLists (L := AlgebraicClosure K) (Q y).s)
    (valid : ∀ x : Spec (CommRingCat.of K) ⟶ X, x ≫ π = 𝟙 _ →
      let y := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ x
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ Z →
      Module.finrank K K ≤ 1 →
      ∀ z : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X, z ≫ 𝟙 X = y →
      (P z).height - (Q z).height ≤ Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
        ((1/2 : ℚ) : ℝ) * ((P z).height - (Q z).height) + N) :
    returnLaw α q p N out := by
  refine ⟨geometric_outside π α q out.2 Z proper outside,?_⟩
  intro xs hx hn
  obtain ⟨x,hπ,nz,hp,hq⟩ := chart xs hx hn
  have e := rational_definition π x hπ (AlgebraicClosure K)
  have bound := valid x hπ (fun bad => nz (Set.mem_of_eq_of_mem e.2.2.symm bad)) e.1 _ (Category.comp_id _)
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  exact descend_height ext α xs p.1 N _ _ hp hq bound
end Q473Plus.Effect.Payload
