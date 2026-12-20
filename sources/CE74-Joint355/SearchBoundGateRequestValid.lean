import Q473Plus.Effect.GateRequestValid
import SearchThresholdActual
import SearchBoundCheckedPlan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Atlas Atlas.Query Cardinal NumberField
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L Ω R J I : Type} [Field K] [Field L] [NumberField L] [DecidableEq L] [Encodable L]
    [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Fintype J] [Encodable J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [CommRing R] [Algebra K R] [Algebra L R] [DecidableEq R] [Encodable K]
    {a : Ranked K} {n m d p l z q : ℕ} (C : SeedAtlas a n)

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxSize 3200 in
theorem gateRequest_validDisc (basis : z = Module.finrank ℚ L)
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
      (_hm : ∀ q, H q ∈ tupleSpace A h t (1,0))
      (_he : ∀ q, (H q).1 = (pivots g (liveEnum q) : X.functionField)⁻¹)
      (_pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : X.functionField)⁻¹)
      (x : Fin d → A i) (span : Algebra.adjoin L (Set.range x) = ⊤)
      (eqs : List (Formula L (Fin d))) (_ : relations x eqs)
      (j₀ : Spec (CommRingCat.of R) ⟶ pullback (a.family.powers.q n ≫ a.family.t) f₀)
      [IsOpenImmersion j₀] (φ : C.R →ₐ[K] R)
      (_ : j₀ ≫ pullback.fst _ f₀ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart)
      (_ : j₀ ≫ pullback.snd _ f₀ = Spec.map (CommRingCat.ofHom (algebraMap L R)))
      (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
      (E : List (Formula K (Fin m))) (_ : relations r E)
      (y : Fin p → R) (_ : Algebra.adjoin L (Set.range y) = ⊤)
      (F : List (Formula L (Fin p))) (_ : relations y F)
      (enumS : ℕ → X.functionField) (enumA : ∀ j, ℕ → A j)
      (_ : Function.Surjective enumS) (_ : ∀ j, Function.Surjective (enumA j))
      (solve : Query L Empty → Bool)
      (_ : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)),
    let u := padCoordinates _ (liveLookup enum (fun q => (liveEnum q).val)) (fun q => (H q).2 i)
    let emit := emitRequest C A H i x span eqs α field hf u M φ r full E y
    ∀ code b, gateRequest A enumS enumA h t H solve eqs y F emit code = Option.some b →
      planValid C Ω solver b := by
  let := baseField π
  intro A j h H hm he pivot x span eqs eqrel j₀ _ φ fst snd r full E rel y yfull F frel
    enumS enumA ontoS ontoA solve correct u emit code req hreq
  obtain ⟨⟨e,b,c,s,W,inv,V⟩,G,ok,⟨σ,hg,dom⟩,rfl⟩ :=
    (gateRequest_iff A enumS enumA h t H solve eqs y F emit ontoS ontoA large correct
      i j x span eqrel yfull frel req).mp ⟨code,hreq⟩
  have compat : (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ j) ≫ π = j₀ ≫ pullback.snd _ f₀ := by
    rw [Category.assoc,show j ≫ π = _ from atlas_base π U aff i,snd,← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a
  have eq := compileMapPlan_eq C φ r full E α (s.2 i) x span y G σ hg
  have valid := checkedPlan_validDisc C (b := b) (c := c) (e := e) basis M table large base f₀ π U aff solver
    ext g idx sub t i enum liveEnum α D f applySolver field hf cover hp norm H hm he pivot
    s W V inv ok x span eqs eqrel j₀ φ fst σ.toRingHom compat r full E rel
  dsimp only [emit,emitRequest]
  rw [eq]
  exact valid
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
