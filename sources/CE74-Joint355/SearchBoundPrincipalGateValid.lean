import Q473Plus.Effect.PrincipalGateValid
import SearchThresholdActual
import SearchBoundGateRequestValid
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query Cardinal NumberField
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L Ω J I : Type} [Field K] [Field L] [NumberField L] [DecidableEq L] [Encodable L]
    [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Fintype J] [Encodable J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Algebra K L] [DecidableEq K] [Encodable K]
    {a : Ranked K} {n m d l z q : ℕ} (C : SeedAtlas a n)

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxSize 3200 in
theorem principalGate_validDisc (basis : z = Module.finrank ℚ L)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : (NumberField.discr L).natAbs ≤ traceDiscriminant M)
    (large : ℵ₀ < #Ω)
    [Countable L] [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (y : Fin m → L) (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations y F)
    (P : Formula K (Fin (C.m+m))) (b : C.R ⊗[K] L)
    (hb : chartExpression (tensorGenerators (K:=K) C.x y) P = b)
    [IsReduced (Localization.Away b)]
    {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
    (π : X ⟶ Spec (CommRingCat.of L)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))
    (solver : Input × ℤ →. Cut) (ext : NormalizedExtension)
(g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (i : J) (enum : Fin q ≃ I) (liveEnum : Fin l ≃ live g) (α : L)
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (applySolver : onEmptyPatch π D g solver) (field : Coeff) (hf : Represents field α)
    (cover : iSup U = ⊤) (hp : ∀ i, genericPoint X ∈ U i)
    (norm : ∀ i k, chartFactor (fun j => pivots g (idx j)) t (0,1) i • D.presheaf.germ _ _ (hp i)
        (frameOfIso D (U i) (f i)) =
      chartFactor (fun j => pivots g (idx j)) t (0,1) k • D.presheaf.germ _ _ (hp k)
        (frameOfIso D (U k) (f k))) :
    letI := baseField π
    let A := fun k => imageRing π (U k)
    let _j := atlasMap π U aff i
    let h := fun k => pivots g (idx k)
    ∀ (H : Fin l → X.functionField × (∀ k, A k))
      (_hm : ∀ q, H q ∈ tupleSpace A h t (1,0))
      (_he : ∀ q, (H q).1 = (pivots g (liveEnum q) : X.functionField)⁻¹)
      (_pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : X.functionField)⁻¹)
      (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
      (eqs : List (Formula L (Fin d))) (_ : relations x eqs)
      (enumS : ℕ → X.functionField) (enumA : ∀ j, ℕ → A j)
      (_ : Function.Surjective enumS) (_ : ∀ j, Function.Surjective (enumA j))
      (solve : Query L Empty → Bool)
      (_ : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)),
    let u := padCoordinates _ (liveLookup enum (fun q => (liveEnum q).val)) (fun q => (H q).2 i)

    ∀ code req, principalGate C A H i x span eqs α field hf u M enumS enumA h t solve
      y hy F hF P b hb code = Option.some req → planValid C Ω solver req := by
  let := baseField π
  intro A _j h H hm he pivot x span eqs eqrel enumS enumA ontoS ontoA solve correct u code req hreq
  let := awayRightAlgebra b
  let : DecidableEq (Localization.Away b) := Classical.decEq _
  let f₀ := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let j₀ := fixedSeedMap C base f₀ rfl b
  obtain ⟨op,fst,snd⟩ := fixedSeedMap_spec C base f₀ rfl b
  let r := principalTuple b (tensorGenerators (K:=K) C.x y)
  let s := principalTuple b (fun j => C.x j ⊗ₜ[K] (1:L))
  have facts := dual_principal C.x y C.full hy C.E F C.rel hF P b hb
  have eq := principalGate_eq C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF P b hb
  dsimp only at eq
  rw [eq] at hreq
  exact gateRequest_validDisc C basis M table large base f₀ π U aff solver ext g idx sub t i enum
    liveEnum α D f applySolver field hf cover hp norm H hm he pivot x span eqs eqrel
    j₀ (awayLeftMap b) fst snd r facts.1 _ facts.2.1 s facts.2.2.1 _ facts.2.2.2.1
    enumS enumA ontoS ontoA solve correct code req hreq
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
