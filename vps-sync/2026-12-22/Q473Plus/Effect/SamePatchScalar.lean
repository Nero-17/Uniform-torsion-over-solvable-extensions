import Q473Plus.Effect.EquationAtlasComplete
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
    {X Y : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective (Fin n))
    (ρ : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ projective (Fin n))
    [IsClosedImmersion (prod.lift ρ f)] (E : Fin n → List (Formula K (Fin n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
theorem same_patch_scalar (r : allPatchRelations π g (Equiv.refl _) E)
    (s : allPatchRelations ρ f (Equiv.refl _) E)
    (y : Spec (CommRingCat.of Ω) ⟶ X) (hy : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
    (i : Fin n) (hv : ⊤ ≤ y ⁻¹ᵁ (g ⁻¹ᵁ coordOpen i)) :
    ∃ z : Spec (CommRingCat.of Ω) ⟶ Y, z ≫ ρ = y ≫ π ∧
      ∃ hu : ⊤ ≤ (z ≫ f) ⁻¹ᵁ coordOpen i, ∀ k,
        chartScalar (U := coordOpen i) (z ≫ f) hu (coordRatio k i) =
        chartScalar (U := coordOpen i) (y ≫ g) hv (coordRatio k i) := by
  let U := g ⁻¹ᵁ coordOpen i
  let _ := (baseRing π U).toAlgebra
  let a : Fin n → Γ(X,U) := fun k => g.app _ (coordRatio k i)
  let x := fun k => chartScalar y hv (a k)
  have eq (p : Formula K (Fin n)) (hp : p ∈ E i) :
      MvPolynomial.eval x (p.poly (algebraMap K Ω)) = 0 := by
    have hz : p.poly id ∈ RingHom.ker (MvPolynomial.aeval (R := K) a).toRingHom := by
      rw [show RingHom.ker (MvPolynomial.aeval (R := K) a).toRingHom = equationIdeal (E i) from r i]
      exact Ideal.subset_span ⟨p,hp,rfl⟩
    have zero : chartExpression a p = 0 := (expression_aeval _ _).symm.trans (RingHom.mem_ker.mp hz)
    exact (scalar_equation π y hy hv a p).symm.trans (by rw [zero]; simp [chartScalar])
  obtain ⟨z,hz,hu,val⟩ := all_patch_point_eval ρ f (Equiv.refl _) E s i x eq
  refine ⟨z,hz.trans hy.symm,hu,fun k => ?_⟩
  exact (scalar_app_pull z f _ hu (coordRatio k i)).symm.trans
    ((val k).trans (scalar_app_pull y g _ hv (coordRatio k i)))
end Q473Plus.Effect.Payload
