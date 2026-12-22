import Q473Plus.Effect.PrimitiveGeometry
import Q473Plus.Effect.BranchSelector
open IntermediateField AlgebraicGeometry CategoryTheory
namespace Q473Plus.Effect.RelativeConstants
variable {K L : Type} [Field K] [Field L] [Algebra K L]
theorem primitive_degree {z : L} (gen : K⟮z⟯ = ⊤) (sep : IsSeparable K z) :
    (minpoly K z).natDegree = Module.finrank K L := by
  rw [← IntermediateField.adjoin.finrank sep.isIntegral, gen]
  exact (IntermediateField.topEquiv : (⊤ : IntermediateField K L) ≃ₐ[K] L).toLinearEquiv.finrank_eq
theorem primitive_specialize {z : algebraicClosure K L}
    {R S : Type} [CommRing R] [CommRing S] (p : Polynomial R)
    (i : R →+* K) (j : S →+* L) (φ : R →+* S) (w : S)
    (hj : Function.Injective j) (hw : j w = z.val)
    (hp : p.map i = minpoly K z) (comm : j.comp φ = (algebraMap K L).comp i) :
    p.eval₂ φ w = 0 := by
  apply hj
  rw [Polynomial.hom_eval₂, map_zero, hw, comm, ← Polynomial.eval₂_map, hp, ← Polynomial.aeval_def]
  change Polynomial.aeval ((algebraicClosure K L).val z) _ = _
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
#print axioms primitive_degree
#print axioms primitive_specialize
end Q473Plus.Effect.RelativeConstants
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Q473Plus.Effect.RelativeConstants
variable {K L k : Type} [Field K] [Field L] [Algebra K L] [Field k]
variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
variable {P : Ranked k → Prop} {a : Subtype P}
theorem handles.primitiveSelector (F : GeometricFamily k)
    (u : F.X ≅ Spec (CommRingCat.of S)) (v : F.B ≅ Spec (CommRingCat.of R))
    (φ : R →+* S) (square : u.hom ≫ Spec.map (CommRingCat.ofHom φ) = F.π ≫ v.hom)
    (z : algebraicClosure K L) (gen : K⟮z⟯ = ⊤) (sep : IsSeparable K z)
    (p : Polynomial R) (monic : p.Monic) (i : R →+* K) (j : S →+* L)
    (w : S) (hj : Function.Injective j) (hw : j w = z.val)
    (hp : p.map i = minpoly K z) (comm : j.comp φ = (algebraMap K L).comp i)
    {s : Strata (Smaller (measure P) a)}
    (valid : handles a (F.overBranches
      (u.hom ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.lift φ w
        (primitive_specialize p i j φ w hj hw hp comm))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot p))) ≫ v.inv)) s) :
    handles a F (.cover (Module.finrank K (algebraicClosure K L)) s) := by
  have deg := monic.natDegree_map i
  rw [hp, primitive_degree gen sep] at deg
  rw [deg]
  exact handles.selector F u v φ square p monic w
    (primitive_specialize p i j φ w hj hw hp comm) valid
#print axioms handles.primitiveSelector
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
