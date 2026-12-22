import Q473Plus.Effect.GeneratedTableData
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas
variable {X : Scheme.{0}} [IsIntegral X] {K I : Type} [Field K] [NumberField K]
  [Fintype I] {n : ℕ} (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [Smooth π] [IsProper π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4800000 in
set_option synthInstance.maxSize 1800 in
theorem direct_table_exception [DecidableEq K] [DecidableEq I] [Encodable K]
    (e : Fin n ≃ I) {q : ℕ} (b : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (E : Fin n → List (Formula K (Fin n)))
    (rel : ∀ i : live g, letI := (baseRing π (projectiveOpen g i)).toAlgebra
                       relations (fun j => allRatio g (e j) i) (E (e.symm i.val)))
    (empty : emptyLogReference π) (solvers : primeSolverReference)
    (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim)
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (m : ℕ) (C : (Fin m → Fin n) → K),
      (∀ i : live g, ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0) ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
        ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
          ∑ w, C w * ∏ a, v (w a) = 0) ∧
      ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
        ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z := by
  obtain ⟨D,can,h⟩ := general
  obtain ⟨r,s,a,charts,hs,ha⟩ := generated_table_data π g e E rel D can
  obtain ⟨left⟩ := fixedLog_iso π empty a.line ha
  obtain ⟨right⟩ := fixedLog_iso π empty D can
  exact table_exception π g e b r s charts hs a ha empty
    (uniformLogMachine (uniformLogReference_of_prime solvers)) E
    (fun i => (affine_relations π g e i _).mpr (rel i)) (scheme_references citations)
    hd dimension ((ratioDimension_iso π (left.symm ≪≫ right)).trans h) ext

include g in
theorem direct_table_nondense (empty : emptyLogReference π)
    (solvers : primeSolverReference) (citations : SchemeCitations) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim)
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z := by
  classical
  have : Countable K := Function.Injective.countable (NumberField.integralBasis K).repr.injective
  let _ : Encodable K := Encodable.ofCountable _
  let B := NumberField.RingOfIntegers.basis K
  let b := B.reindex (Fintype.equivFin _)
  let e := (Fintype.equivFin I).symm
  let _ : ∀ i : live g, Algebra K Γ(X,projectiveOpen g i) :=
    fun i => (baseRing π (projectiveOpen g i)).toAlgebra
  choose H hH using fun i : live g =>
    finite_relations (K := K) (fun j => allRatio g (e j) i)
  let E := fun k => if h : Nonempty (g ⁻¹ᵁ coordOpen (e k)) then H ⟨e k,h⟩ else []
  have rel (i : live g) : relations (fun j => allRatio g (e j) i) (E (e.symm i.val)) := by
    have he : Nonempty (g ⁻¹ᵁ coordOpen (e (e.symm i.val))) := by rw [e.apply_symm_apply]; exact i.property
    rw [show E (e.symm i.val) = H i from (dite_eq_left he).trans
      (congrArg H (Subtype.ext (e.apply_symm_apply i.val)))]
    exact hH i
  obtain ⟨_,_,_,_,h⟩ := direct_table_exception π g e b E rel empty solvers citations
    hd dimension general ext
  exact h
end Q473Plus.Effect.Payload
