import CommonQuotient
import Q473Plus.Effect.DualPrincipal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query MvPolynomial
open scoped TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 2000000
variable {L K : Type} [Field L] [Field K] [Algebra K L] {a : Ranked K} {n m : ℕ}

theorem sourceEquationIso {S : Type} [CommRing S] [Algebra L S]
    (E : List (Formula L (Fin m))) (x : Fin m → S)
    (full : Algebra.adjoin L (Set.range x) = ⊤) (rel : relations x E) :
    Nonempty (affineEquations E ≃ₐ[L] S) := by
  have onto : Function.Surjective (aeval (R := L) x) := by
    rw [Algebra.adjoin_range_eq_range_aeval] at full
    intro y
    change y ∈ (aeval (R := L) x).range
    rw [full]
    trivial
  unfold affineEquations
  have eq : RingHom.ker (aeval (R := L) x).toRingHom = equationIdeal E := rel
  rw [← eq]
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective onto⟩

theorem sourceSeedOpen (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (h : C.R ⊗[K] L) (E : List (Formula L (Fin m)))
    (x : Fin m → Localization.Away h)
    (full : letI := awayRightAlgebra h
            Algebra.adjoin L (Set.range x) = ⊤)
    (rel : letI := awayRightAlgebra h
           relations x E) :
    ∃ j : Spec (CommRingCat.of (affineEquations E)) ⟶
        pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))),
      IsOpenImmersion j ∧
      j ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
        Spec.map (CommRingCat.ofHom (algebraMap L (affineEquations E))) := by
  letI := awayRightAlgebra h
  obtain ⟨e⟩ := sourceEquationIso E x full rel
  obtain ⟨c,oc,_,right⟩ := away_seed_exists C base
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) rfl h
  let i : CommRingCat.of (Localization.Away h) ≅ CommRingCat.of (affineEquations E) :=
    { hom := CommRingCat.ofHom e.symm.toRingHom
      inv := CommRingCat.ofHom e.toRingHom
      hom_inv_id := by apply ConcreteCategory.hom_ext; intro z; exact e.apply_symm_apply z
      inv_hom_id := by apply ConcreteCategory.hom_ext; intro z; exact e.symm_apply_apply z }
  letI : IsIso (Spec.map i.hom) :=
    ⟨Spec.map i.inv, by rw [← Spec.map_comp, i.inv_hom_id, Spec.map_id],
      by rw [← Spec.map_comp, i.hom_inv_id, Spec.map_id]⟩
  letI : IsOpenImmersion c := oc
  refine ⟨Spec.map i.hom ≫ c, inferInstance, ?_⟩
  rw [Category.assoc,right,← Spec.map_comp]
  congr 1
  ext z
  exact e.symm.commutes z
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
