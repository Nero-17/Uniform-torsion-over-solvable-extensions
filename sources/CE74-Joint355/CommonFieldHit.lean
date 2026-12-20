import SearchParams
import CommonChartBase
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K] {a : Ranked K} {n : ℕ}

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
theorem dominates_decided
    {L Ω : Type} [Field L] [NumberField L] [DecidableEq L] [Encodable L]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω] [FiniteDimensional K L]
    (solvers : primeSolverReference) (ι : L →ₐ[K] Ω)
    (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)
    {c m b : ℕ} (model : Query K (Fin c)) (z : Fin c → L)
    (H : Fin b → List (Formula L (Fin b))) (i : Fin b)
    (α : L) (field : Coeff) (rep : Payload.Represents field α) (ref : SimmonsTowsner Ω)
    (ticket : ℕ) (pass : equationAtlasCheck (fieldDecision decideAtlas α field rep) H ticket = true)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (F : List (Formula K (Fin m ⊕ Fin c))) (G : Fin b → Formula K (Fin m ⊕ Fin c))
    (accept : fieldDecision decideAtlas α field rep (closeParams z (regularGraph model (basicPatch E w) (vanishes E)
      (vanishes F) (graphEqs G))) = true)
    (same : H i = E.map (specializeGraphParameter z)) (hi : i ∈ liveIndices H)
    [IsReduced (affineEquations (F.map (specializeGraphParameter z)))]
    (j : Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter z)))) ⟶ pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [IsOpenImmersion j]
    (sourceBase : j ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K L))) = Spec.map (CommRingCat.ofHom (algebraMap L (affineEquations (F.map (specializeGraphParameter z))))))
    [Nonempty (Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter z)))))]
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t) (Spec.map (CommRingCat.ofHom (algebraMap K L))))]
    (geom : GeometricallyIrreducible (equationBase H))
    {dim : ℕ} (hd : 0 < dim) (dimension : topologicalKrullDim (equationTarget H) = dim)
    (general : ∀ [inst : IsIntegral (equationTarget H)], ∃ D, fixedCanonical (equationBase H) D ∧ ratioDimension (equationBase H) D = dim) :
    (atlasRealized solvers L ι empty).val.dominates a n := by
  classical
  let solve := fieldDecision decideAtlas α field rep
  have correct := fieldDecision_correct (Ω := Ω) decideAtlas α field rep decideAtlas_correct
  have h := (closeParams_spec (Ω := Ω) α field rep z _).mp accept
  obtain ⟨integ,sm,prop,closed,rels⟩ := equation_atlas_checked solve ref correct H ticket pass
  let t := equationBase H
  let g := equationCoordinates H
  have ne : Nonempty (g ⁻¹ᵁ coordOpen i) :=
    (liveIndices_spec t g (Equiv.refl _) H rels i).mp hi
  let U := g ⁻¹ᵁ coordOpen i
  letI := (baseRing t U).toAlgebra
  have au : IsAffineOpen U := projective_affine g t ⟨i,ne⟩
  let x : Fin b → Γ(equationTarget H,U) := fun l => g.app _ (coordRatio l i)
  have span : Algebra.adjoin L (Set.range x) = ⊤ := all_chart_generates t g (Equiv.refl _) i
  have rel : relations x (E.map (specializeGraphParameter z)) := by rw [← same]; exact rels i
  have ft : Algebra.FiniteType L Γ(equationTarget H,U) := by
    exact ⟨Set.finite_range x |>.toFinset,by simpa using span⟩
  obtain ⟨r,gen,src⟩ := affineEquations_data (F.map (specializeGraphParameter z))
  obtain ⟨_,_,σ,_,dom⟩ := realizeRegular (A := Γ(equationTarget H,U)) (T := equationTarget H) model z E w F G h au.fromSpec x span rel r gen src
  let p := Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ au.fromSpec
  have compat : p ≫ t = j ≫ pullback.snd _ (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    unfold p
    rw [Category.assoc,chartBaseMap t au,sourceBase,← Spec.map_comp]
    congr 1
    ext u
    exact σ.commutes u
  obtain ⟨D,can,big⟩ := general (inst := integ)
  exact ⟨b,equationTarget H,integ,t,g,closed,sm,prop,geom,D,dim,can,dimension,hd,big,
    (Spec.map (CommRingCat.ofHom (algebraMap K L)) : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),rfl,by assumption,Spec (CommRingCat.of (affineEquations (F.map (specializeGraphParameter z)))),by assumption,j,p,
    inferInstance,dom,compat⟩
#print axioms dominates_decided
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
