import Q473Plus.Effect.GeometryPlan
import SearchThresholdActual
import SearchBoundPlanValid
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query Cardinal NumberField
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L Ω R J I : Type} [Field K] [Field L] [NumberField L] [DecidableEq L] [Encodable L]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Fintype J] [Encodable J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra K R] [DecidableEq R] [Encodable K]
    {a : Ranked K} {n m d e b c l z q : ℕ} (C : SeedAtlas a n)

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxSize 3200 in
theorem geometryPlan_validDisc (basis : z = Module.finrank ℚ L)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : (NumberField.discr L).natAbs ≤ traceDiscriminant M)
    (large : ℵ₀ < #Ω)
    [Countable L] [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f₀ : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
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
    let j := atlasMap π U aff i
    let h := fun k => pivots g (idx k)
    ∀ (H : Fin l → X.functionField × (∀ k, A k))
      (hm : ∀ q, H q ∈ tupleSpace A h t (1,0))
      (he : ∀ q, (H q).1 = (pivots g (liveEnum q) : X.functionField)⁻¹)
      (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : X.functionField)⁻¹)
      (s : X.functionField × (∀ k, A k)) (_ : s ∈ tupleSpace A h t (-1,e)) (_ : 0 < e)
      (W : J → X.functionField × (∀ k, A k)) (_ : ∀ j, W j ∈ tupleSpace A h t (b,-1))
      (_ : ∀ j, IsUnit ((W j).2 j))
      (V : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → L)
      (_ : ∀ i j q, ∑ w, V (i,j,q) w • (∏ k, ∏ u, (H (w k u)).1) =
        s.1 * ((H i).1 * ((W j).1 * (H q).1 ^ c)^e))
      (_ : s ≠ 0) (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
      (eqs : List (Formula L (Fin d))) (_ : relations x eqs)
      (j₀ : Spec (CommRingCat.of R) ⟶ pullback (a.family.powers.q n ≫ a.family.t) f₀)
      [IsOpenImmersion j₀] (φ : C.R →ₐ[K] R)
      (_ : j₀ ≫ pullback.fst _ f₀ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart)
      (σ : A i →+* R) [IsDominant (Spec.map (CommRingCat.ofHom σ) ≫ j)]
      (_ : (Spec.map (CommRingCat.ofHom σ) ≫ j) ≫ π = j₀ ≫ pullback.snd _ f₀)
      (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
      (E : List (Formula K (Fin m))) (_ : relations r E),
    let N := absoluteCut (targetThreshold (b := b) (c := c) V M) (traceDiscriminant M)
    let u := padCoordinates _ (liveLookup enum (fun q => (liveEnum q).val)) (fun q => (H q).2 i)
    let p := (contactPacket A H W α hf.2 b c i x span u).val
    planValid C Ω solver (Encodable.encode (packPlan C φ σ r full E α (s.2 i) x),
      field,equations α hf.2 eqs,p,N) := by
  let := baseField π
  intro A j h H hm he pivot s hs ha W ht units V eq sn x span eqs eqrel j₀ _ φ fst σ _ compat r full E rel
  obtain ⟨pair,P,Q,laws⟩ := candidate_packet (b := b) π U aff g idx sub t i enum liveEnum α c
    D f cover hp norm H W hm he ht units x field hf eqs eqrel span
  exact affinePlan_validDisc C (b := b) (c := c) basis M table A h t H hm pivot s hs ha W ht units
    V eq sn i x span eqs eqrel α hf.2 _ pair large base f₀ j₀ φ fst j σ π compat r full E rel
    (atlas_base π U aff i) solver D g enum applySolver ext field hf P Q laws
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
