import Q473Plus.Effect.FunctionFieldFG
import Q473Plus.Effect.NormalizedAllPatch
import Q473Plus.Effect.NormalizedTable
import Q473Plus.Effect.CodedTableExceptionValues
import Q473Plus.Effect.CodedAtlas
import Q473Plus.Effect.NumberedTableExceptionValues
import Q473Plus.Effect.LiveIndices
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Atlas
variable {X : Scheme.{0}} [IsIntegral X] {K I : Type} [Field K] [NumberField K]
  [Fintype I] {n : ℕ} (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  [Smooth π] [IsProper π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4800000 in
set_option synthInstance.maxSize 1800 in
theorem dimensional_all_patch_exception [DecidableEq K] [DecidableEq I] [Encodable K]
    (e : Fin n ≃ I) {q : ℕ} (b : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (E : Fin n → List (Formula K (Fin n)))
    (all : allPatchRelations π g e E)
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
  have rel := allPatchRelations.liveOnly π g e E all
  obtain ⟨D,can,h⟩ := general
  let _ := baseField π
  let _ : ∀ i : live g, Algebra K Γ(X,projectiveOpen g i) :=
    fun i => (baseRing π (projectiveOpen g i)).toAlgebra
  have rank : Module.finrank X.functionField (KaehlerDifferential K X.functionField) = dim := by
    obtain ⟨t,dt,ht⟩ := function_field_dimension π
    have eq : t = dim := by exact_mod_cast dt.symm.trans dimension
    exact (differential_rank_of_trdeg ht).symm.trans eq
  have chartData := coded_atlas π g e E rel D can
  dsimp only at chartData
  rw [rank] at chartData
  obtain ⟨ok,charts,hs,a,ha,trans⟩ := chartData
  let m := dim
  let S := fun i : live g => codedSheet m (E (e.symm i.val)) (ok i)
  let r := fun i => (S i).rows.card
  let s := fun i u => chartExpression (fun j => allRatio g (e j) i) ((S i).cut u)
  let J := Σ i, Fin (r i)
  let c := fun i j : J =>
    let f := (S j.1).transition (S i.1) j.2 i.2 (e.symm i.1.val)
    let x := fun k => genericRatios g j.1 (e k)
    chartExpression x f.1 / chartExpression x f.2
  obtain ⟨left⟩ := fixedLog_iso π empty a.line ha
  obtain ⟨right⟩ := fixedLog_iso π empty D can
  exact normalized_table_exception_values π g e (liveNumbering π g e E all) b r s charts hs a c (fun i j _ => (trans i j).2) ha empty
    (uniformLogMachine (uniformLogReference_of_prime solvers)) E
    (fun i => (affine_relations π g e i _).mpr (rel i)) ok (fun j => (S j.1).cut j.2)
    (fun _ => rfl) (fun i q => (S i.1).transition (S q.1) i.2 q.2 (e.symm q.1.val))
    (fun i q => ⟨(trans q i).1,rfl⟩) (scheme_references citations)
    hd dimension ((ratioDimension_iso π (left.symm ≪≫ right)).trans h) ext

end Q473Plus.Effect.Payload


