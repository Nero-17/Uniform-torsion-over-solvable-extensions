import Q473Plus.Effect.CheckedPlan
import Q473Plus.Effect.ShrinkGenerated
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
theorem geometryPlan_exists (basis : Module.Basis (Fin z) ℤ (𝓞 L))
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix basis (basis i))
    (large : ℵ₀ < #Ω)
    [Countable L] [LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f₀ : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f₀]
    {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
    (π : X ⟶ Spec (CommRingCat.of L)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (aff : ∀ i, IsAffineOpen (U i))
    (solver : Input × ℤ →. Cut) (ext : NormalizedExtension)
(g : X ⟶ projective I) (idx : J → live g)
    (sub : ∀ i, U i ≤ projectiveOpen g (idx i)) (t : J → X.functionFieldˣ)
    (i : J) (enum : Fin q ≃ I) (liveEnum : Fin l ≃ live g) (α : L)
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (U i) ≅ SheafOfModules.unit _)
    (applySolver : onEmptyPatch π D g solver) (field : Coeff) (hf : Represents field α)
    {Y : Scheme.{0}} [IrreducibleSpace Y]
    (source : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f₀) [IsOpenImmersion source]
    (map : Y ⟶ X) [IsDominant map] (compat : map ≫ π = source ≫ pullback.snd _ f₀)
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
      {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
      (_ : ∀ j, Algebra.adjoin L (Set.range (gens j)) = ⊤)
      (aux : J → X.functionFieldˣ) (δ : J → ℕ)
      (ratios : ∀ j q, (aux j : X.functionField) * (h q : X.functionField)^(δ j) ∈ A q)
      (_ : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
      (_ : ∀ j q, (t j : X.functionField) / (t q : X.functionField) ∈
        Algebra.adjoin L (insert (((aux j : X.functionField) * (h q : X.functionField)^(δ j))⁻¹) (A q : Set X.functionField)))
      (_ : ∀ j, (H j).1 ≠ 0)
      (B : Fin l → Subalgebra L X.functionField)
      (_ : ∀ q, B q = Algebra.adjoin L (Set.range fun j => (H j).1 / (H q).1))
      {F : Fin l → Type} (sel : ∀ q, F q → J)
      (_ : ∀ q j, (H q).1 = (↑(h (sel q j)) : X.functionField)⁻¹)
      (cuts : ∀ q, F q → B q) (_ : ∀ q j, (cuts q j : X.functionField) ≠ 0)
      (_ : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
      (_ : ∀ q j, A (sel q j) ≤ Algebra.adjoin L (insert (cuts q j : X.functionField)⁻¹ (B q : Set X.functionField)))
      (_ : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0),
    ∃ b, planValid C Ω solver b := by
  classical
  let := baseField π
  intro A j h H hm he pivot ar gens generates aux δ ratios unit overlap hn B coord F sel piv cuts nz covers refineChart big
  obtain ⟨e,b,c,s,W,V,inv,pass⟩ := sectionGate_exists A gens generates h t i H hm pivot
    aux δ ratios unit overlap hn B coord sel piv cuts nz covers refineChart big
  obtain ⟨eqs,eqrel⟩ := finite_relations (K := L) (gens i)
  obtain ⟨O,hO,alg,φ,σ,m,r,E,_,dom,fst,comm,_,full,rel⟩ :=
    shrink_generated C f₀ base source map π compat j
  letI := alg
  letI := dom
  exact ⟨_,checkedPlan_valid C (b := b) (c := c) (e := e) basis M table large base f₀ π U aff solver
    ext g idx sub t i enum liveEnum α D f applySolver field hf cover hp norm H hm he pivot
    s W V inv pass (gens i) (generates i) eqs eqrel (hO.fromSpec ≫ source) φ fst σ comm r full E rel⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
