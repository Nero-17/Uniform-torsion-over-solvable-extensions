import Q473Plus.Effect.ProjectiveAuxiliary
import Q473Plus.Effect.GateRequestExists
import Q473Plus.Effect.ProjectivePresentation
import Q473Plus.Effect.TableException
import Q473Plus.Effect.ImageAtlas

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Cardinal
variable {I L Ω : Type} [Field L] [Countable L] [DecidableEq L] [Encodable L]
  [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Fintype I]
  {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
  (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
  [IsClosedImmersion (prod.lift π g)] {l : ℕ}

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 2400 in
theorem projective_table_gate (d : Fin l ≃ live g)
    (r : live g → ℕ) (s : ∀ i, Fin (r i) → Γ(X,projectiveOpen g i))
    (charts : ∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i)
    (hs : ∀ j : Σ i, Fin (r i), Nonempty (X.basicOpen (s j.1 j.2)))
    (a : Transitions (fun j : Σ i, Fin (r i) => X.basicOpen (s j.1 j.2)))
    (c : (Σ i, Fin (r i)) → (Σ i, Fin (r i)) → X.functionField)
    (hc : ∀ i j : Σ i, Fin (r i), letI : ∀ j : Σ i, Fin (r i), Nonempty (X.basicOpen (s j.1 j.2)) := hs
                 letI : Nonempty (X.basicOpen (s i.1 i.2) ⊓ X.basicOpen (s j.1 j.2) : X.Opens) :=
                   affine_meet_nonempty
                 X.germToFunctionField _ (a.val i j) = c i j)
    [IsProper π] [Smooth π] (refs : SchemeCitations) {dim : ℕ}
    (dimension : topologicalKrullDim X = dim) (hd : 0 < dim) (general : ratioDimension π a.line = dim)
    [Fintype (live g)] [Encodable (Σ i, Fin (r i))] [DecidableEq (Σ i, Fin (r i))]
    (f : ℕ → X.functionField) (onto : Function.Surjective f)
    (solve : Query L Empty → Bool) (large : ℵ₀ < #Ω)
    (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω)) :
    letI := baseField π
    let J := Σ i, Fin (r i)
    let U := fun j : J => X.basicOpen (s j.1 j.2)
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
  let _ := baseField π
  intro J U A h aff i
  let _ : ∀ j, Nonempty (U j) := hs
  let _ : Nonempty J := ⟨i⟩
  obtain ⟨hp,u,aux,δ,ratios,unit,overlapU,normU⟩ :=
    projective_overlap π g (J := J) Sigma.fst (fun j => s j.1 j.2) hs a.line a.triv
  have ht : ∀ j k, X.presheaf.germ (U j ⊓ U k) (genericPoint X) ⟨hp j,hp k⟩
      (a.val j k) = c j k := hc
  let t := tableScalars c i (table_nonzero a hp c ht i)
  have norm := table_normalization a hp c ht i h
  have overlap (j k : J) : (t j : X.functionField) / (t k : X.functionField) ∈
      Algebra.adjoin L (insert (((aux j : X.functionField) * (h k : X.functionField)^(δ j))⁻¹)
        (A k : Set X.functionField)) := by
    rw [show (t j : X.functionField) / (t k : X.functionField) =
      (u j : X.functionField) / (u k : X.functionField) from
        (table_transfer a hp c ht i h u normU j k).symm]
    exact overlapU j k
  obtain ⟨H,B,cuts,mem,he,pivot,hn,coord,piv,nz,covers,_,refineChart⟩ :=
    live_exact_system π g d r s charts hs t
  choose y hy0 hys gen eqs rel using fun j : J =>
    projective_presentation π g d j.1 (s j.1 j.2)
  have ontoA := fun j => chartEnum_onto (y j) (gen j)
  refine ⟨hp,t,H,y,eqs i,fun _ => rfl,hy0,hys,norm,mem,he,pivot,gen,rel i,ontoA,?_⟩
  have cover : iSup U = ⊤ := by
    unfold U
    rw [iSup_sigma]
    simp only [charts,projective_cover]
  have big := projective_auxiliary π refs a.line U aff cover a.triv hp h t norm dimension hd general (fun q => (H q).1) pivot
  intro R _ _ _ p v F span source σ _ emit
  exact gateRequest_exists A f (fun j => chartEnum (K := L) (y j)) h t H solve (eqs i) v F emit
    y gen i mem pivot aux δ ratios unit overlap hn B coord (fun q k => ⟨d q,k⟩) piv cuts nz covers
    (fun q j => (refineChart q j).le) big onto ontoA large correct i (atlasMap π U aff i)
    (y i) (gen i) (rel i) span source σ

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
