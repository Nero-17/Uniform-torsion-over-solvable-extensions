import Q473Plus.Effect.DescendHeight
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} {K : Type} [Field K] (π : X ⟶ Spec (CommRingCat.of K))

theorem point_over (z : X) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (x : Spec (CommRingCat.of L) ⟶ X),
      x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) ∧
      ∀ t, x t = z := by
  let L := X.residueField z
  let f := Spec.preimage (X.fromSpecResidueField z ≫ π)
  letI : Algebra K L := f.hom.toAlgebra
  exact ⟨L,inferInstance,inferInstance,X.fromSpecResidueField z,
    (Spec.map_preimage _).symm,X.fromSpecResidueField_apply z⟩

theorem geometric_outside (α : K) (q : EqPatch) (p : Poly) (Z : Set X) (proper : Z ≠ Set.univ)
    (law : ∀ (L : Type) [Field L] [Algebra K L] (x : Spec (CommRingCat.of L) ⟶ X),
      x ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
      x (IsLocalRing.closedPoint L) ∉ Z →
      ∃ xs, holds q (algebraMap K L α) xs ∧ eval (algebraMap K L α) xs p ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (xs : List L),
      holds q (algebraMap K L α) xs ∧ eval (algebraMap K L α) xs p ≠ 0 := by
  obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr proper
  obtain ⟨L,fl,alg,x,hx,eq⟩ := point_over π z
  exact ⟨L,fl,alg,law L x hx (fun bad => hz (Set.mem_of_eq_of_mem (eq (IsLocalRing.closedPoint L)).symm bad))⟩
end Q473Plus.Effect.Payload
