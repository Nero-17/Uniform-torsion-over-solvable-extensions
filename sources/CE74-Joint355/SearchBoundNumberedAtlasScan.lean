import Q473Plus.Effect.NumberedAtlasScan
import SearchThresholdActual
import SearchBoundFixedAtlasScan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {I L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Fintype I]
  {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)] {l : ℕ}

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000 in
set_option synthInstance.maxSize 4500 in
theorem numbered_atlas_scanDisc {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L] [Algebra K Ω] [DecidableEq I]
    {a₀ : Ranked K} {n m z q : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (basis : z = Module.finrank ℚ L)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : (NumberField.discr L).natAbs ≤ traceDiscriminant M)
    (enum : Fin q ≃ I) (α : L) (field : Coeff) (hf : Represents field α)
    (solver : Input × ℤ →. Cut) (ext : NormalizedExtension)
    (P : Fin q → List (Formula L (Fin q))) (all : allPatchRelations π g enum P)
    [Smooth π] [IsProper π] (refs : SchemeCitations)
    (applySolver : ∀ D, fixedCanonical π D → prescribedEmpty (n := q) π D g solver)
    (D : X.Modules) (can : fixedCanonical π D) (empty : emptyLogReference π)
    {dim : ℕ} (dimension : topologicalKrullDim X = dim) (hd : 0 < dim)
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    letI := baseField π
    ∃       (ok : ∀ i : live g, ValidJacobianInput (P (enum.symm i.val))),
      let d := liveNumbering π g enum P all
      let b := dim
      let S := fun i : live g => codedSheet b (P (enum.symm i.val)) (ok i)
      let r := fun i => (S i).rows.card
      let J := Σ i, Fin (r i)
      letI := numberedFintype d
      letI := patchEncodable d r
      letI := numberedPatchDecidableEq d r
      let j₀ := firstLiveIndex π g enum P all (has_live g)
      let test := erasedTest (P (enum.symm j₀.val)) (ok j₀)
      let idx := fun j : J => d.symm j.1
      let piv := pivotUnitCode (K := L) (enum.symm j₀.val) (fun k => enum.symm (d k).val)
      let cut := fun j : J => liveCutCode (enum.symm j.1.val) ((S j.1).cut j.2)
      let lookup := liveLookup enum (fun q => (d q).val)
      let G := tableGeneratorCode test idx piv cut
      let X₀ := tableFirstCode test piv
      let B := piv ∘ idx
      ∃ hJ : Nonempty J,
        let i := firstPatch d r hJ
        let T := tableUnitCode test (fun j : J => enum.symm j.1.val)
          (fun j i : J => (S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)) i
        let loc := localHCode X₀ B i
        let pad := padCode X₀ B i lookup
        letI := (seed_tensor_reduced (L:=L) C).2
        let E := projectiveEquations (fun k => enum.symm (d k).val) (P (enum.symm i.1.val)) ((S i.1).cut i.2)
        ∃ hit : fractionDigitHit test G loc pad i,
        let generate := fractionScan C test B T X₀ loc G pad i E α field hf M solve w hw F hF hit
        (∀ v req, generate v = some req → planValid C Ω solver req) ∧
        (ratioDimension π D = dim → ∀ (e : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
          (_ : e = Spec.map (CommRingCat.ofHom (algebraMap K L)))
          [IrreducibleSpace ↥(pullback (a₀.family.powers.q n ≫ a₀.family.t) e)]
          {Y : Scheme.{0}} [Nonempty Y]
          (j : Y ⟶ pullback (a₀.family.powers.q n ≫ a₀.family.t) e) [IsOpenImmersion j]
          (p : Y ⟶ X) [IsDominant p], p ≫ π = j ≫ pullback.snd _ e →
          ∃ v req, generate v = some req) := by
  obtain ⟨ok,out⟩ := fixed_atlas_scanDisc π g C base w hw F hF basis M table enum α field hf solver ext
    P all refs applySolver D can empty dimension hd solve large correct
  refine ⟨ok,?_⟩
  intro d b S r J j₀ test idx piv cut lookup G X₀ B
  let _ := baseField π
  let _ : ∀ i : live g, Algebra L Γ(X,projectiveOpen g i) :=
    fun i => (baseRing π (projectiveOpen g i)).toAlgebra
  have chartData := coded_atlas π g enum P (allPatchRelations.liveOnly π g enum P all) D can
  dsimp only at chartData
  have rank := rank_matches π dim dimension
  rw [← rank] at chartData
  obtain ⟨_,charts,_⟩ := chartData
  let s := fun i u => chartExpression (fun j => allRatio g (enum j) i) ((S i).cut u)
  have cover : (⨆ j : J, X.basicOpen (s j.1 j.2)) = ⊤ := by
    rw [iSup_sigma]
    exact (iSup_congr (fun i => charts i)).trans (projective_cover g)
  have h : genericPoint X ∈ (⨆ j : J, X.basicOpen (s j.1 j.2)) := by
    rw [cover]
    trivial
  obtain ⟨j,_⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  have hJ : Nonempty J := ⟨j⟩
  exact ⟨hJ, @out (numberedFintype d) (patchEncodable d r) (numberedPatchDecidableEq d r) j₀ (firstPatch d r hJ)⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
