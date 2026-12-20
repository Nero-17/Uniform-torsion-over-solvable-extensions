import Q473Plus.Effect.ScanCorrect
import SearchThresholdActual
import SearchBoundPrincipalGateValid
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
theorem scanPrincipal_validDisc [CharZero K] [FiniteDimensional K L] (basis : z = Module.finrank ℚ L)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : (NumberField.discr L).natAbs ≤ traceDiscriminant M)
    (large : ℵ₀ < #Ω)
    [Countable L] [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (y : Fin m → L) (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations y F)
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

    letI := (seed_tensor_reduced (L:=L) C).2
    ∀ code req, scanPrincipal C A H i x span eqs α field hf u M enumS enumA h t solve
      y hy F hF code = Option.some req → planValid C Ω solver req := by
  let := baseField π
  intro A _j h H hm he pivot x span eqs eqrel enumS enumA ontoS ontoA solve correct u
  let := (seed_tensor_reduced (L:=L) C).2
  intro v req hv
  obtain ⟨P,code,hcode⟩ := (scanPrincipal_iff C A H i x span eqs α field hf u M enumS enumA h t
    solve y hy F hF req).mp ⟨v,hv⟩
  exact principalGate_validDisc C basis M table large base y hy F hF P _ rfl π U aff solver ext g idx
    sub t i enum liveEnum α D f applySolver field hf cover hp norm H hm he pivot x span eqs eqrel
    enumS enumA ontoS ontoA solve correct code req hcode
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Cardinal Atlas NumberField TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K L S J : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [Algebra K L] [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L]
  [Fintype J] [Encodable J] [DecidableEq J] [DecidableEq K]
  {a : Ranked K} {n m d l q z : ℕ} (C : SeedAtlas a n)

set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2500000
theorem scanPrincipal_existsDisc [CharZero K] [FiniteDimensional K L] {Ω : Type} [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
  (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
  (i : J) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
  (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
  (u : Fin q → A i) (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
  (enumS : ℕ → S) (enumA : ∀ j, ℕ → A j) (h t : J → Sˣ)
  (solve : Query L Empty → Bool)
  (y : Fin m → L) (hy : Algebra.adjoin K (Set.range y) = ⊤)
  (F : List (Formula K (Fin m))) (hF : relations y F)
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin L (Set.range (gens j)) = ⊤)
    (j₀ : J)
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (aux : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (aux j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin L (insert (((aux j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra L S)
    (coord : ∀ q, B q = Algebra.adjoin L (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin L (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0)
 (hsurj : Function.Surjective enumS) (hg : ∀ j, Function.Surjective (enumA j))
    (large : ℵ₀ < #Ω) (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))

    (source : relations x eqs)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (hbase : f = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t) f)]
    {Y T : Scheme.{0}} [Nonempty Y] [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (τ : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ τ = j ≫ pullback.snd _ f)
    (k : Spec (CommRingCat.of (A i)) ⟶ T) [IsOpenImmersion k]
    (baseT : k ≫ τ = Spec.map (CommRingCat.ofHom (algebraMap L (A i)))) :
    letI := (seed_tensor_reduced (L:=L) C).2
    ∃ v b, scanPrincipal C A H i x span eqs α field hf u M enumS enumA h t solve y hy F hF v =
      some b := by
  let := (seed_tensor_reduced (L:=L) C).2
  obtain ⟨P,code,b,hb⟩ := principalGate_exists C A H i x span eqs α field hf u M enumS enumA h t
    solve y hy F hF gens generates j₀ mem pivot aux δ ratios unit overlap hn B coord idx piv cuts nz
    covers refineChart big hsurj hg large correct source base f hbase j p τ compat k baseT
  obtain ⟨v,hv⟩ := (scanPrincipal_iff C A H i x span eqs α field hf u M enumS enumA h t solve
    y hy F hF b).mpr ⟨P,code,hb⟩
  exact ⟨v,b,hv⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
