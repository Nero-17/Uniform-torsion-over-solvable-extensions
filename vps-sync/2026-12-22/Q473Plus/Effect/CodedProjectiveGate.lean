import Q473Plus.Effect.ProjectiveTableGate
import Q473Plus.Effect.ProjectiveFieldEnum
import Q473Plus.Effect.CodedAllPatchException
import Q473Plus.Effect.ProjectiveAtlasCode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {I L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Fintype I]
  {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)] {n : ℕ}

set_option maxHeartbeats 7200000 in
set_option synthInstance.maxSize 2400 in
theorem coded_projective_gate [NumberField L] [DecidableEq I]
    [Smooth π] [IsProper π] (refs : SchemeCitations)
    (e : Fin n ≃ I) (α : L) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (D : X.Modules) (can : fixedCanonical π D) (empty : emptyLogReference π)
    {dim : ℕ} (dimension : topologicalKrullDim X = dim) (hd : 0 < dim)
    (general : ratioDimension π D = dim)
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    letI := baseField π
    letI : ∀ i : live g, Algebra L Γ(X,projectiveOpen g i) :=
      fun i => (baseRing π (projectiveOpen g i)).toAlgebra
    ∃ (m : ℕ) (P : Fin n → List (Formula L (Fin n))) (all : allPatchRelations π g e P)
      (ok : ∀ i : live g, ValidJacobianInput (P (e.symm i.val))),
      atlasDecode α m = some P ∧
      let d := liveNumbering π g e P all
      let l := (liveIndices P).card
      let b := Module.finrank X.functionField (KaehlerDifferential L X.functionField)
      let S := fun i : live g => codedSheet b (P (e.symm i.val)) (ok i)
      let r := fun i => (S i).rows.card
      let s := fun i u => chartExpression (fun j => allRatio g (e j) i) ((S i).cut u)
      let J := Σ i, Fin (r i)
      let U := fun j : J => X.basicOpen (s j.1 j.2)
      let c := fun i j : J =>
        let w := (S j.1).transition (S i.1) j.2 i.2 (e.symm i.1.val)
        let x := fun k => genericRatios g j.1 (e k)
        chartExpression x w.1 / chartExpression x w.2
      iSup U = ⊤ ∧ ∃ (hs : ∀ j, Nonempty (U j)) (a : Transitions U),
      fixedCanonical π a.line ∧
      ∀ [Fintype (live g)] [Encodable J] [DecidableEq J] (j₀ : live g),
      let f := targetFractionEnum (fun k => genericRatios g j₀ (e k))
        (erasedTest (P (e.symm j₀.val)) (ok j₀))
      Function.Surjective f ∧
      letI : ∀ j, Nonempty (U j) := hs
      letI : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
      let A := fun j => imageRing π (U j)
      let h := fun j : J => pivots g j.1
      let aff : ∀ j : J, IsAffineOpen (U j) := fun j => (projective_affine g π j.1).basicOpen _
      ∀ i : J, ∃ (hp : ∀ j, genericPoint X ∈ U j) (t : J → X.functionFieldˣ)
        (H : Fin l → X.functionField × (∀ j, A j))
        (y : ∀ j, Fin (l+1) → A j) (E : List (Formula L (Fin (l+1)))),
        (∀ j, (t j : X.functionField) = c i j) ∧
        (∀ j, (y j 0 : X.functionField) =
          (X.germToFunctionField _ (s j.1 j.2))⁻¹) ∧
        (∀ j q, (y j (Fin.succ q) : X.functionField) =
          (pivots g j.1 : X.functionField) / (pivots g (d q) : X.functionField)) ∧
        (∀ j k, chartFactor h t (0,1) j • a.line.presheaf.germ _ _ (hp j)
          (frameOfIso a.line (U j) (a.triv j)) =
          chartFactor h t (0,1) k • a.line.presheaf.germ _ _ (hp k)
          (frameOfIso a.line (U k) (a.triv k))) ∧
        (∀ q, H q ∈ tupleSpace A h t (1,0)) ∧
        (∀ q, (H q).1 = (pivots g (d q) : X.functionField)⁻¹) ∧
        (∀ j, ∃ q, (H q).1 = (h j : X.functionField)⁻¹) ∧
        (∀ j, Algebra.adjoin L (Set.range (y j)) = ⊤) ∧ relations (y i) E ∧
        (∀ j, Function.Surjective (chartEnum (K := L) (y j))) ∧
        (
        ∀ {R : Type} [CommRing R] [Algebra L R] [DecidableEq R] {p : ℕ}
          (v : Fin p → R) (F : List (Formula L (Fin p)))
          (_ : Algebra.adjoin L (Set.range v) = ⊤) (_ : relations v F)
          (σ : A i →ₐ[L] R) [IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ atlasMap π U aff i)]
          (emit : SectionWitness A l → (Fin (l+1) → Formula L (Fin p)) → RawRequest),
          ∃ code b, gateRequest A f (fun j => chartEnum (K := L) (y j)) h t H solve E v F emit code =
            some b) := by
  obtain ⟨m,P,dec,all⟩ := atlasDecode_projective α gen π g e
  have rel := allPatchRelations.liveOnly π g e P all
  let _ := baseField π
  let _ : ∀ i : live g, Algebra L Γ(X,projectiveOpen g i) :=
    fun i => (baseRing π (projectiveOpen g i)).toAlgebra
  obtain ⟨ok,charts,hs,a,ha,trans⟩ := coded_atlas π g e P rel D can
  refine ⟨m,P,all,ok,dec,?_⟩
  intro d l b S r s J U c
  have cover : iSup U = ⊤ := by
    unfold U
    rw [iSup_sigma]
    exact (iSup_congr fun i => show (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i from charts i).trans (projective_cover g)
  refine ⟨cover,hs,a,ha,?_⟩
  intro _ _ _ j₀ f
  have onto := (projective_field_enum π g e j₀ _ (ok j₀) (rel j₀)).1
  obtain ⟨left⟩ := fixedLog_iso π empty a.line ha
  obtain ⟨right⟩ := fixedLog_iso π empty D can
  exact ⟨onto,projective_table_gate π g d r s charts hs a c (fun i j => (trans i j).2)
    refs dimension hd ((ratioDimension_iso π (left.symm ≪≫ right)).trans general)
    f onto solve large correct⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
