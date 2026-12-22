import Q473Plus.Effect.ScanCorrect
import Q473Plus.Effect.ProjectiveGate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {I L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Fintype I]
  {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)] {l : ℕ}

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxSize 4500 in
theorem projective_scan {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Algebra K L] [FiniteDimensional K L] [NumberField L] [Algebra K Ω] [DecidableEq I]
    {a₀ : Ranked K} {n m z q : ℕ} (C : SeedAtlas a₀ n)
    [LocallyOfFiniteType (a₀.family.powers.q n ≫ a₀.family.t)]
    (base : C.chart ≫ (a₀.family.powers.q n ≫ a₀.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (w : Fin m → L) (hw : Algebra.adjoin K (Set.range w) = ⊤)
    (F : List (Formula K (Fin m))) (hF : relations w F)
    (basis : Module.Basis (Fin z) ℤ (𝓞 L))
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix basis (basis i))
    (enum : Fin q ≃ I) (α : L) (field : Coeff) (hf : Represents field α)
    (solver : Input × ℤ →. Cut) (ext : NormalizedExtension)
     (d : Fin l ≃ live g)
    (r : live g → ℕ) (s : ∀ i, Fin (r i) → Γ(X,projectiveOpen g i))
    (charts : ∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i)
    (hs : ∀ j : Σ i, Fin (r i), Nonempty (X.basicOpen (s j.1 j.2)))
    (a : Transitions (fun j : Σ i, Fin (r i) => X.basicOpen (s j.1 j.2)))
    [IsProper π] [Smooth π] (refs : SchemeCitations) {dim : ℕ}
    (dimension : topologicalKrullDim X = dim) (hd : 0 < dim) (general : ratioDimension π a.line = dim)
    [Fintype (live g)] [Encodable (Σ i, Fin (r i))] [DecidableEq (Σ i, Fin (r i))]
    (i : Σ j, Fin (r j)) (applySolver : onEmptyPatch π a.line g solver)
    (f : ℕ → X.functionField) (onto : Function.Surjective f)
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    ∃ generate : ℕ → Option RawRequest,
      (∀ v req, generate v = some req → planValid C Ω solver req) ∧
      (∀ (e : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
        (_ : e = Spec.map (CommRingCat.ofHom (algebraMap K L)))
        [IrreducibleSpace ↥(pullback (a₀.family.powers.q n ≫ a₀.family.t) e)]
        {Y : Scheme.{0}} [Nonempty Y]
        (j : Y ⟶ pullback (a₀.family.powers.q n ≫ a₀.family.t) e) [IsOpenImmersion j]
        (p : Y ⟶ X) [IsDominant p], p ≫ π = j ≫ pullback.snd _ e →
        ∃ v req, generate v = some req) := by
  let := baseField π
  let J := Σ j, Fin (r j)
  let U := fun j : J => X.basicOpen (s j.1 j.2)
  let : ∀ j, Nonempty (U j) := hs
  let A := fun j => imageRing π (U j)
  let h := fun j : J => pivots g j.1
  let aff : ∀ j : J, IsAffineOpen (U j) := fun j => (projective_affine g π j.1).basicOpen _
  obtain ⟨hp,t,H,y,E,norm,mem,he,pivot,gen,rel,ontoA,gate⟩ :=
    projective_gate π g d r s charts hs a refs dimension hd general f onto solve large correct i
  have cover : iSup U = ⊤ := by
    unfold U
    rw [iSup_sigma]
    simp only [charts,projective_cover]
  let u := padCoordinates _ (liveLookup enum (fun q => (d q).val)) (fun q => (H q).2 i)
  let := (seed_tensor_reduced (L:=L) C).2
  let enumA := fun j => chartEnum (K:=L) (y j)
  refine ⟨scanPrincipal C A H i (y i) (gen i) E α field hf u M f enumA h t solve w hw F hF,?_,?_⟩
  · exact scanPrincipal_valid C basis M table large base w hw F hF π U aff solver ext g Sigma.fst
      (fun j => X.basicOpen_le _) t i enum d α a.line a.triv applySolver field hf cover hp norm
      H mem he pivot (y i) (gen i) E rel f enumA onto ontoA solve correct
  · intro e hbase _ Y _ j _ p _ compat
    obtain ⟨P,σ,_,dom,_⟩ := formula_seed_dominant C base e hbase w hw j p π compat
      (atlasMap π U aff i) (atlas_base π U aff i)
    let b := chartExpression (tensorGenerators (K:=K) C.x w) P
    let := awayRightAlgebra b
    let : DecidableEq (Localization.Away b) := Classical.decEq _
    have facts := dual_principal C.x w C.full hw C.E F C.rel hF P b rfl
    let R := principalTuple b (tensorGenerators (K:=K) C.x w)
    let V := principalTuple b (fun j => C.x j ⊗ₜ[K] (1:L))
    let emit := emitRequest C A H i (y i) (gen i) E α field hf u M (awayLeftMap b) R facts.1
      (refineEquations (tensorEquations C.E F) P) V
    obtain ⟨code,req,hreq⟩ := gate V _ facts.2.2.1 facts.2.2.2.1 σ emit
    obtain ⟨v,hv⟩ := (scanPrincipal_iff C A H i (y i) (gen i) E α field hf u M f enumA h t solve
      w hw F hF req).mpr ⟨P,code,by rw [principalGate_eq]; exact hreq⟩
    exact ⟨v,req,hv⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
