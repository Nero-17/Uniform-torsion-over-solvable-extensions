import Q473Plus.Effect.FlatSearch
import Mathlib.RingTheory.AdjoinRoot
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {R : Type} [CommRing R] [IsDomain R]
theorem monic_branch_rank (p : Polynomial R) (hp : p.Monic) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot p)))
    IsFinite f ∧ AlgebraicGeometry.Flat f ∧ ∀ x, f.finrank x = p.natDegree := by
  let := hp.free_adjoinRoot
  let := hp.finite_adjoinRoot
  dsimp only
  have hf : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot p)))) := by
    apply (IsFinite.SpecMap_iff _).mpr
    exact RingHom.finite_algebraMap.mpr inferInstance
  have hg : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot p)))) := by
    apply AlgebraicGeometry.Flat.SpecMap_iff.mpr
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  refine ⟨hf,hg,fun x => ?_⟩
  refine (Scheme.Hom.finrank_SpecMap_algebraMap R (AdjoinRoot p) x).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact (AdjoinRoot.powerBasis' hp).finrank
#print axioms monic_branch_rank
namespace Ranked
variable {K : Type} [Field K] {P : Ranked K → Prop} {a : Subtype P}
theorem handles.monicBranches (F : GeometricFamily K) (p : Polynomial R) (hp : p.Monic)
    (j : F.B ≅ Spec (CommRingCat.of R))
    (q : F.X ⟶ Spec (CommRingCat.of (AdjoinRoot p)))
    (factor : q ≫ Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot p))) = F.π ≫ j.hom)
    {s : Strata (Smaller (measure P) a)}
    (valid : handles a (F.overBranches q
      (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot p))) ≫ j.inv)) s) :
    handles a F (.cover p.natDegree s) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot p)))
  obtain ⟨hf,hg,rank⟩ := monic_branch_rank p hp
  refine handles.finiteBranches F q (f ≫ j.inv) ?_ valid p.natDegree ?_
  · dsimp only [f]
    rw [← Category.assoc,factor,Category.assoc,j.hom_inv_id,Category.comp_id]
  intro b _
  obtain ⟨A,ring,alg,fin,hA,⟨ev⟩⟩ :=
    finiteFlat_charts f p.natDegree (b ≫ j.hom) (rank _).le
  refine ⟨A,ring,alg,fin,hA,?_⟩
  let incl : {t : Spec (CommRingCat.of K) ⟶ _ // t ≫ f ≫ j.inv = b} ↪
      {t : Spec (CommRingCat.of K) ⟶ _ // t ≫ f = b ≫ j.hom} :=
    ⟨fun t => ⟨t.val,by
      simpa only [Category.assoc,j.inv_hom_id,Category.comp_id] using
        congrArg (fun z => z ≫ j.hom) t.property⟩,by
        intro x y h
        have hx := congrArg Subtype.val h
        exact Subtype.ext hx⟩
  exact ⟨incl.trans ev⟩
#print axioms handles.monicBranches
end Ranked
end Q473Plus.Effect.Payload.GeometricFamily
