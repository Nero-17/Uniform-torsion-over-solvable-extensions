import Q473Plus.Effect.ProjectiveEquations
import Q473Plus.Effect.ScalePivotCode
import Q473Plus.Effect.ScaledTableScan
import Q473Plus.Effect.TableChartOnto
import Q473Plus.Effect.CodedProjectiveCertificates
import Q473Plus.Effect.TableFractionScan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open TensorProduct NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {I L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Fintype I]
  {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)] {l : ℕ}

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 5500000 in
set_option synthInstance.maxSize 4500 in
theorem explicit_projective_scan {K : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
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
    ∃ (index : ℕ) (P : Fin q → List (Formula L (Fin q))) (all : allPatchRelations π g enum P)
      (ok : ∀ i : live g, ValidJacobianInput (P (enum.symm i.val))),
      atlasDecode α index = some P ∧
      let d := liveNumbering π g enum P all
      let l := (liveIndices P).card
      let b := Module.finrank X.functionField (KaehlerDifferential L X.functionField)
      let S := fun i : live g => codedSheet b (P (enum.symm i.val)) (ok i)
      let r := fun i => (S i).rows.card
      let J := Σ i, Fin (r i)
      ∀ [Fintype (live g)] [Encodable J] [DecidableEq J] (j₀ : live g),
      let test := erasedTest (P (enum.symm j₀.val)) (ok j₀)
      let idx := fun j : J => d.symm j.1
      let piv := pivotUnitCode (K := L) (enum.symm j₀.val) (fun k => enum.symm (d k).val)
      let cut := fun j : J => liveCutCode (enum.symm j.1.val) ((S j.1).cut j.2)
      let lookup := liveLookup enum (fun q => (d q).val)
      let G := tableGeneratorCode test idx piv cut
      let X₀ := tableFirstCode test piv
      let B := piv ∘ idx
      ∀ i : J,
        let T := tableUnitCode test (fun j : J => enum.symm j.1.val)
          (fun j i : J => (S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)) i
        let loc := localHCode X₀ B i
        let pad := padCode X₀ B i lookup
        letI := (seed_tensor_reduced (L:=L) C).2
        let E := projectiveEquations (fun k => enum.symm (d k).val) (P (enum.symm i.1.val)) ((S i.1).cut i.2)
        ∃ hit : fractionDigitHit test G loc pad i,
        let generate := fractionScan C test B T X₀ loc G pad i E α field hf M solve w hw F hF hit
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
  intro d l b S r J fi en de j₀ test idx piv cut lookup G X₀ B i T loc pad E
  let := (seed_tensor_reduced (L:=L) C).2
  let s := fun i u => chartExpression (fun j => allRatio g (enum j) i) ((S i).cut u)
  let U := fun j : J => X.basicOpen (s j.1 j.2)
  let c := fun i j : J =>
    let w := (S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)
    let x := fun k => genericRatios g j.1 (enum k)
    chartExpression x w.1 / chartExpression x w.2
  let v := fun k => genericRatios g j₀ (enum k)
  let f := targetFractionEnum v test
  let : ∀ j, Nonempty (U j) := hs
  let : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
  let A := fun j => imageRing π (U j)
  let h := fun j : J => pivots g j.1
  have onto := (projective_field_enum π g enum j₀ _ (ok j₀) (rel j₀)).1
  obtain ⟨left⟩ := fixedLog_iso π empty a.line ha
  obtain ⟨right⟩ := fixedLog_iso π empty D can
  have big : ratioDimension π a.line = dim := (ratioDimension_iso π (left.symm ≪≫ right)).trans general
  have hz := idealTest_zero _ _ ((affine_relations π g enum j₀ _).mpr (rel j₀)) _
    (erasedTest_correct _ (ok j₀))
  obtain ⟨_,t,H,y,_,tc,hy0,hys,_,mem,he,_,geny,_,_⟩ :=
    projective_table_gate π g d r s charts hs a c (fun i j => (trans i j).2)
      refs dimension hd big f onto solve large correct i
  have full := geny i
  have eqrel := projective_equations_correct π g enum d P all i.1 ((S i.1).cut i.2)
    (s i.1 i.2) rfl (A i) (y i) (hy0 i) (hys i)
  have valid := projective_table_scan π g C base w hw F hF basis M table enum α field hf solver ext
    d r s charts hs a c (fun i j => (trans i j).2) refs dimension hd big i
    (applySolver a.line ha) f onto solve large correct t H y E tc hy0 hys mem he full eqrel
  have hcut (j : J) := liveCutCode_rep π g enum j₀ j.1 (s j.1 j.2) ((S j.1).cut j.2) rfl _ rfl
  have ht (j : J) : representsFraction v (T j) (t j : X.functionField) := by
    rw [tc]
    exact transitionRatioCode_rep g enum (fun j : J => j.1) j₀ _ hz
      (fun j i : J => (S j.1).transition (S i.1) j.2 i.2 (enum.symm i.1.val)) j i
      ⟨(trans i j).1,rfl⟩
  let p := fun k => (pivots g (d k) : X.functionField)
  have hh (j : J) : p (idx j) = (h j : X.functionField) := by
    simp only [p,idx,h,Equiv.apply_symm_apply]
  have ontoA := fun j => chartEnum_onto (y j) (geny j)
  have hp := scalePivotUnitCode_correct (K:=L) g enum j₀ d
  obtain ⟨hit,eq⟩ := scaledTableScan C test idx piv cut T lookup i E α field hf M solve w hw F hF
    v hz _ h t H y full p _ (pivots g j₀) onto ontoA hp hcut ht hh he mem hy0
    (fun j k => by rw [hh]; exact hys j k)
  refine ⟨hit,?_⟩
  intro generate
  constructor
  · intro k req hk
    obtain ⟨v,hv⟩ := (eq req).mp ⟨k,hk⟩
    exact valid.1 v req hv
  · intro e hbase _ Y _ j _ p _ compat
    obtain ⟨v,req,hv⟩ := valid.2 e hbase j p compat
    obtain ⟨k,hk⟩ := (eq req).mpr ⟨v,hv⟩
    exact ⟨k,req,hk⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
