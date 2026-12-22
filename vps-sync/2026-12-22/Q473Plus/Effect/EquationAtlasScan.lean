import Q473Plus.Effect.EquationAtlasCheck
import Q473Plus.Effect.NumberedAtlasScan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000 in
set_option synthInstance.maxSize 4500 in
theorem equation_atlas_scan {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L] [Algebra K Ω]
    {a₀ : Ranked K} {n m z q : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (basis : Module.Basis (Fin z) ℤ (𝓞 L))
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix basis (basis i))
    (α : L) (field : Coeff) (hf : Represents field α)
    (solver : Input × ℤ →. Cut) (ext : NormalizedExtension)
    (P : Fin q → List (Formula L (Fin q)))
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
    (ref : Atlas.Query.SimmonsTowsner Ω) (code : ℕ) (accept : equationAtlasCheck solve P code = true)
    (refs : SchemeCitations) :
    let X := equationTarget P
    let π := equationBase P
    let g := equationCoordinates P
    let enum := Equiv.refl (Fin q)
    let checked := equation_atlas_checked solve ref correct P code accept
    letI : IsIntegral X := checked.1
    letI : Smooth π := checked.2.1
    letI : IsProper π := checked.2.2.1
    letI : IsClosedImmersion (prod.lift π g) := checked.2.2.2.1
    let all := checked.2.2.2.2
    ∀ (applySolver : ∀ D, fixedCanonical π D → prescribedEmpty (n := q) π D g solver)
      (D : X.Modules), fixedCanonical π D → emptyLogReference π →
      ∀ {dim : ℕ}, topologicalKrullDim X = dim → 0 < dim →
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

  intro X π g enum checked
  letI : IsIntegral X := checked.1
  letI : Smooth π := checked.2.1
  letI : IsProper π := checked.2.2.1
  letI : IsClosedImmersion (prod.lift π g) := checked.2.2.2.1
  exact fun applySolver D can empty dim dimension hd =>
    numbered_atlas_scan π g C base w hw F hF basis M table enum α field hf solver ext
      P checked.2.2.2.2 refs applySolver D can empty dimension hd solve large correct
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
