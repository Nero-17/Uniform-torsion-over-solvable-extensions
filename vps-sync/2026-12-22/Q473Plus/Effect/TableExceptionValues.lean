import Q473Plus.Effect.DenominatorSearch
import Q473Plus.Effect.FrameTableTransfer
import Q473Plus.Effect.OverlapGenerators
import Q473Plus.Effect.TransitionTriv
import Q473Plus.Effect.UniformLogMachine
import Q473Plus.Effect.InputEquation
import Q473Plus.Effect.ProperCut
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {X : Scheme.{0}} [IsIntegral X] {l n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem table_exception_values [Encodable K] (e : Fin n ≃ I)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (r : live g → ℕ) (s : ∀ i, Fin (r i) → Γ(X,projectiveOpen g i))
    (charts : ∀ i, (⨆ k, X.basicOpen (s i k)) = projectiveOpen g i)
    (hs : ∀ j : Σ i, Fin (r i), Nonempty (X.basicOpen (s j.1 j.2)))
    (a : Transitions (fun j : Σ i, Fin (r i) => X.basicOpen (s j.1 j.2)))
    (c : (Σ i, Fin (r i)) → (Σ i, Fin (r i)) → X.functionField)
    (hc : ∀ i j : Σ i, Fin (r i), ∀ hp : genericPoint X ∈
      X.basicOpen (s i.1 i.2) ⊓ X.basicOpen (s j.1 j.2),
      X.presheaf.germ _ (genericPoint X) hp (a.val i j) = c i j)
    (canonical : fixedCanonical π a.line) (empty : emptyLogReference π)
    (machine : UniformLogMachine)
    (E : Fin n → List (Atlas.Formula K (Fin n)))
    (rel : letI := baseField π; ∀ i : live g, relations (K := K) (R := X.functionField)
      (by letI := baseField π; exact fun j => genericRatios g i (e j)) (E (e.symm i.val)))
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π a.line = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (m : ℕ) (C : (Fin m → Fin n) → K),
      (∀ i : live g, ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0) ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
        ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
          ∑ w, C w * ∏ a, v (w a) = 0) ∧
      ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
        ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z := by
  classical
  let _ := baseField π
  let J := Σ i, Fin (r i)
  let U := fun j : J => X.basicOpen (s j.1 j.2)
  let _ : ∀ j, Nonempty (U j) := hs
  let _ := Fintype.ofFinite (live g)
  have cover : (⨆ j : Σ i, Fin (r i), X.basicOpen (s j.1 j.2)) = ⊤ := by
    rw [iSup_sigma]
    simp only [charts,projective_cover]
  have h : genericPoint X ∈ (⨆ j : Σ i, Fin (r i), X.basicOpen (s j.1 j.2)) := by
    rw [cover]
    trivial
  obtain ⟨j₀,_⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  let _ : Nonempty J := ⟨j₀⟩
  let _ : Encodable J := Fintype.toEncodable J
  have aff (j : J) : IsAffineOpen (U j) := (projective_affine g π j.1).basicOpen _
  let d := (Fintype.equivFin (live g)).symm
  let A := fun j : J => imageRing π (U j)
  let H₀ := fun j : J => pivots g j.1
  let hp : ∀ j : J, genericPoint X ∈ U j := fun j =>
    ((genericPoint_spec X).mem_open_set_iff (U j).isOpen).mpr (by simpa using (show Nonempty (U j) from hs j))
  have hval : ∀ i j, X.presheaf.germ (U i ⊓ U j) (genericPoint X) ⟨hp i,hp j⟩
      (a.val i j) = c i j := fun i j => hc i j _
  let t := tableScalars c j₀ (table_nonzero a hp c hval j₀)
  have norm := table_normalization a hp c hval j₀ H₀
  let _ : ∀ i : live g, Nonempty (projectiveOpen g i) := fun i => i.property
  let x := fun j : J => (Fin.cons (X.germToFunctionField _ (s j.1 j.2))⁻¹
      (fun k => X.germToFunctionField _ (projectiveRatio g (d k) j.1)) :
      Fin (Fintype.card (live g)+1) → X.functionField)
  have gens : ∀ j, A j = Algebra.adjoin K (Set.range (x j)) :=
    fun j => (overlap_generators π g d j.1 (s j.1 j.2)).symm
  have ok (i : J) : ∃ f δ, denominatorSpec A H₀ t i f δ := by
    obtain ⟨_,u,f,δ,ratios,unit,overlap,unorm⟩ :=
      projective_overlap π g (J := J) Sigma.fst (fun j => s j.1 j.2) hs a.line a.triv
    refine ⟨f i,δ i,ratios i,unit i,fun q => ?_⟩
    have eq : (u i : X.functionField) / (u q : X.functionField) =
      (t i : X.functionField) / (t q : X.functionField) :=
      table_transfer a hp c hval j₀ H₀ u unorm i q
    rw [← eq]
    exact overlap i q
  let data := fun i => searchDenominator x A H₀ t i gens (ok i)
  let f := fun i => (data i).val.1
  let δ := fun i => (data i).val.2
  have ratios : ∀ i q, (f i : X.functionField) * (H₀ q : X.functionField)^δ i ∈ A q :=
    fun i => (data i).property.choose
  have unit (i) : IsUnit (⟨_,ratios i i⟩ : A i) := (data i).property.choose_spec.1
  have overlap := fun i => (data i).property.choose_spec.2
  obtain ⟨H,B,cuts,mem,he,pivot,hn,coord,piv,nz,covers,⟨back,inv⟩,refineChart⟩ :=
    live_exact_system π g d r s charts hs t
  obtain ⟨m,C,nonzero,zero⟩ := inputEquation π U aff (AlgebraicClosure K) g Sigma.fst
    (fun j => X.basicOpen_le _) t e d b₀ (fun i => Algebra.leftMulMatrix b₀ (b₀ i))
    (fun _ => rfl) a.line a.triv machine.solver (machine.canonical π g a.line canonical empty n) refs hd dimension general ext cover hp norm
    j₀ H he mem pivot f δ ratios unit overlap hn B coord (fun q k => ⟨d q,k⟩) piv cuts nz covers
    refineChart (back j₀).1 (back j₀).2 (fun i => (b₀ i : K)) (fun _ => rfl) back inv E (fun q => rel (d q)) machine.code machine.implements
  let i := (has_live g).some
  exact ⟨m,C,nonzero,zero,proper_cut π g e C i (nonzero i) zero⟩
end
end Q473Plus.Effect.Payload
