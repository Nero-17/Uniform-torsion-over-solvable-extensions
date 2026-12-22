import Q473Plus.Effect.PivotUnitCode
import Q473Plus.Effect.LiveInputCode
import Q473Plus.Effect.TableUnitCode
import Q473Plus.Effect.CodedProjectiveGate
import Q473Plus.Effect.ProjectiveTableScan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {I L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Fintype I]
  {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)] {l : ℕ}

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 4500 in
theorem coded_projective_certificates {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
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
    (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    [Smooth π] [IsProper π] (refs : SchemeCitations)
    (applySolver : ∀ D, fixedCanonical π D → onEmptyPatch π D g solver)
    (D : X.Modules) (can : fixedCanonical π D) (empty : emptyLogReference π)
    {dim : ℕ} (dimension : topologicalKrullDim X = dim) (hd : 0 < dim)
    (general : ratioDimension π D = dim)
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    letI := baseField π
    letI : ∀ i : live g, Algebra L Γ(X,projectiveOpen g i) :=
      fun i => (baseRing π (projectiveOpen g i)).toAlgebra
    ∃ (index : ℕ) (P : Fin q → List (Formula L (Fin q))) (all : allPatchRelations π g enum P)
      (ok : ∀ i : live g, ValidJacobianInput (P (enum.symm i.val))),
      atlasDecode α index = some P ∧
      let d := liveNumbering π g enum P all
      let l := (liveIndices P).card
      let b := Module.finrank X.functionField (KaehlerDifferential L X.functionField)
      let S := fun i : live g => codedSheet b (P (enum.symm i.val)) (ok i)
      let r := fun i => (S i).rows.card
      let s := fun i u => chartExpression (fun j => allRatio g (enum j) i) ((S i).cut u)
      let J := Σ i, Fin (r i)
      let U := fun j : J => X.basicOpen (s j.1 j.2)
      let c := fun i j : J =>
        let w := (S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)
        let x := fun k => genericRatios g j.1 (enum k)
        chartExpression x w.1 / chartExpression x w.2
      iSup U = ⊤ ∧ ∃ (hs : ∀ j, Nonempty (U j)) (a : Transitions U),
      fixedCanonical π a.line ∧
      (∀ i j : J, representsFraction (fun k => genericRatios g j.1 (enum k))
        ((S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)) (c i j)) ∧
      ∃ anchor : Fin q, anchor = enum.symm (has_live g).some.val ∧
      ∀ [Fintype (live g)] [Encodable J] [DecidableEq J] (j₀ : live g),
      let f := targetFractionEnum (fun k => genericRatios g j₀ (enum k))
        (erasedTest (P (enum.symm j₀.val)) (ok j₀))
      Function.Surjective f ∧
      let v := fun k => genericRatios g j₀ (enum k)
      let test := erasedTest (P (enum.symm j₀.val)) (ok j₀)
      (∀ p, test p = true ↔ chartExpression v p = 0) ∧
      (∀ k, representsFraction (K := L) v (pivotUnitCode anchor (fun j => enum.symm (d j).val) k)
        (pivots g (d k) : X.functionField)) ∧
      letI : ∀ j, Nonempty (U j) := hs
      letI : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
      let A := fun j => imageRing π (U j)
      let h := fun j : J => pivots g j.1
      (∀ j : J, representsFraction (K := L) v
        (liveCutCode (enum.symm j.1.val) ((S j.1).cut j.2))
        (X.germToFunctionField _ (s j.1 j.2))) ∧
      ∀ i : J, ∃ (hp : ∀ j, genericPoint X ∈ U j) (t : J → X.functionFieldˣ)
        (H : Fin l → X.functionField × (∀ j, A j))
        (y : ∀ j, Fin (l+1) → A j) (E : List (Formula L (Fin (l+1)))),
        (∀ j, (t j : X.functionField) = c i j) ∧
        (∀ j, representsFraction (K := L) v (tableUnitCode test (fun j : J => enum.symm j.1.val)
          (fun j i : J => (S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)) i j)
          (t j : X.functionField)) ∧
        (∀ j, (y j 0 : X.functionField) =
          (X.germToFunctionField _ (s j.1 j.2))⁻¹) ∧
        (∀ j q, (y j (Fin.succ q) : X.functionField) =
          (pivots g j.1 : X.functionField) / (pivots g (d q) : X.functionField)) ∧
        (∀ q, H q ∈ tupleSpace A h t (1,0)) ∧
        (∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹) ∧
        ∃ full : Algebra.adjoin L (Set.range (y i)) = ⊤, relations (y i) E ∧
        let u := padCoordinates _ (liveLookup enum (fun q => (d q).val)) (fun q => (H q).2 i)
        letI := (seed_tensor_reduced (L:=L) C).2
        let generate := scanPrincipal C A H i (y i) full E α field hf u M f
          (fun j => chartEnum (K:=L) (y j)) h t solve w hw F hF
       
        (∀ v req, generate v = some req → planValid C Ω solver req) ∧
        (∀ (e : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
          (_ : e = Spec.map (CommRingCat.ofHom (algebraMap K L)))
          [IrreducibleSpace ↥(pullback (a₀.family.powers.q n ≫ a₀.family.t) e)]
          {Y : Scheme.{0}} [Nonempty Y]
          (j : Y ⟶ pullback (a₀.family.powers.q n ≫ a₀.family.t) e) [IsOpenImmersion j]
          (p : Y ⟶ X) [IsDominant p], p ≫ π = j ≫ pullback.snd _ e →
          ∃ v req, generate v = some req) := by
  obtain ⟨index,P,dec,all⟩ := atlasDecode_projective α gen π g enum
  have rel := allPatchRelations.liveOnly π g enum P all
  let _ := baseField π
  let _ : ∀ i : live g, Algebra L Γ(X,projectiveOpen g i) :=
    fun i => (baseRing π (projectiveOpen g i)).toAlgebra
  obtain ⟨ok,charts,hs,a,ha,trans⟩ := coded_atlas π g enum P rel D can
  refine ⟨index,P,all,ok,dec,?_⟩
  intro d l b S r s J U c
  have cover : iSup U = ⊤ := by
    unfold U
    rw [iSup_sigma]
    exact (iSup_congr fun i => show (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i from charts i).trans (projective_cover g)
  have rep (i j : J) : representsFraction (fun k => genericRatios g j.1 (enum k))
      ((S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)) (c i j) :=
    ⟨(trans i j).1,rfl⟩
  refine ⟨cover,hs,a,ha,rep,enum.symm (has_live g).some.val,rfl,?_⟩
  intro _ _ _ j₀ f
  have onto := (projective_field_enum π g enum j₀ _ (ok j₀) (rel j₀)).1
  obtain ⟨left⟩ := fixedLog_iso π empty a.line ha
  obtain ⟨right⟩ := fixedLog_iso π empty D can
  have big : ratioDimension π a.line = dim := (ratioDimension_iso π (left.symm ≪≫ right)).trans general
  have hz := idealTest_zero _ _ ((affine_relations π g enum j₀ _).mpr (rel j₀)) _
    (erasedTest_correct _ (ok j₀))
  refine ⟨onto,hz,pivotUnitCode_correct g enum j₀ d,?_⟩
  let : ∀ j, Nonempty (U j) := hs
  let : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
  intro A h
  refine ⟨fun j => liveCutCode_rep π g enum j₀ j.1 (s j.1 j.2) ((S j.1).cut j.2) rfl _ rfl,?_⟩
  intro i
  obtain ⟨hp,t,H,y,E,ht,hy0,hys,_,mem,he,_,full,rel,_⟩ :=
    projective_table_gate π g d r s charts hs a c (fun i j => (trans i j).2)
      refs dimension hd big f onto solve large correct i
  refine ⟨hp,t,H,y,E,ht,?_,hy0,hys,mem,he,full i,rel,?_⟩
  · intro j
    rw [ht]
    exact transitionRatioCode_rep g enum (fun j : J => j.1) j₀ _ hz
      (fun j i : J => (S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)) j i (rep i j)
  exact projective_table_scan π g C base w hw F hF basis M table enum α field hf solver ext
    d r s charts hs a c (fun i j => (trans i j).2) refs dimension hd big i
    (applySolver a.line ha) f onto solve large correct t H y E ht hy0 hys mem he (full i) rel
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
