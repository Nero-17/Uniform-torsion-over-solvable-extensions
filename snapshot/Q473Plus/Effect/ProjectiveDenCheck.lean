import Q473Plus.Effect.EncodedDenSearch
import Q473Plus.Effect.TransitionRatioCode
import Q473Plus.Effect.OverlapCode
import Q473Plus.Effect.PivotCode
import Q473Plus.Effect.TableScalarRatios
import Q473Plus.Effect.AffineRelations
import Q473Plus.Effect.ErasedJacobian
namespace Q473Plus.Effect.Payload
open Atlas CategoryTheory AlgebraicGeometry
variable {K I J : Type} [Field K] [Encodable K] [DecidableEq K] [Fintype J] {n m : ℕ}

def projectiveDenCheck (E : List (Formula K (Fin n))) (ok : ValidJacobianInput E)
    (idx : J → Fin n) (D : Fin m → Fin n) (cut : J → Formula K (Fin n))
    (p : J → J → FractionPair K n) (i : J) : DenCode K J (m+1) → Bool :=
  let test := erasedTest E ok
  encodedDenCheck test (fun q => overlapCode test (idx q) D (cut q))
    (pivotCode idx) (transitionRatioCode test idx p) i

set_option maxHeartbeats 500000 in
set_option synthInstance.maxSize 1800 in
theorem projectiveDenCheck_eq {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    (e : Fin n ≃ I) (d : Fin m ≃ live g) (base : live g)
    (E : List (Formula K (Fin n))) (ok : ValidJacobianInput E)
    (rel : letI := (baseRing π (projectiveOpen g base)).toAlgebra
           relations (fun k => allRatio g (e k) base) E)
    (idx : J → live g) (cut : J → Formula K (Fin n))
    (p : J → J → FractionPair K n) {U : J → X.Opens} (a : Transitions U)
    (hp : ∀ i, genericPoint X ∈ U i) (c : J → J → X.functionField)
    (hc : ∀ i j, X.presheaf.germ (U i ⊓ U j) (genericPoint X) ⟨hp i,hp j⟩ (a.val i j) = c i j)
    (trans : letI := baseField π
             ∀ i q, representsFraction (fun k => genericRatios g (idx i) (e k)) (p i q) (c q i))
    (j₀ i : J) :
    letI := baseField π
    letI : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
    letI : ∀ j : live g, Algebra K Γ(X,projectiveOpen g j) :=
      fun j => (baseRing π (projectiveOpen g j)).toAlgebra
    let s := fun j => chartExpression (fun k => allRatio g (e k) (idx j)) (cut j)
    let x := fun j => (Fin.cons (X.germToFunctionField _ (s j))⁻¹
      (fun k => X.germToFunctionField _ (projectiveRatio g (d k) (idx j))) :
      Fin (m+1) → X.functionField)
    projectiveDenCheck E ok (fun j => e.symm (idx j).val) (fun k => e.symm (d k).val) cut p i =
      denCheck x (fun j => pivots g (idx j)) (tableScalars c j₀ (table_nonzero a hp c hc j₀)) i := by
  intro s x
  let := baseField π
  let : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
  let : ∀ j : live g, Algebra K Γ(X,projectiveOpen g j) :=
    fun j => (baseRing π (projectiveOpen g j)).toAlgebra
  have hz := idealTest_zero _ E ((affine_relations π g e base E).mpr rel) _
    (erasedTest_correct E ok)
  refine encodedDenCheck_eq (erasedTest E ok)
    (fun j => overlapCode (erasedTest E ok) (e.symm (idx j).val) (fun k => e.symm (d k).val) (cut j))
    (pivotCode (fun j => e.symm (idx j).val))
    (transitionRatioCode (erasedTest E ok) (fun j => e.symm (idx j).val) p)
    i (fun k => genericRatios g base (e k)) hz x (fun j => pivots g (idx j))
    (tableScalars c j₀ (table_nonzero a hp c hc j₀)) ?_ (pivotCode_correct g e base idx) ?_
  · intro j k
    have hs : X.germToFunctionField _ (s j) =
        chartExpression (fun r => genericRatios g (idx j) (e r)) (cut j) :=
      expression_map (chartEmbedding π (projectiveOpen g (idx j)))
        (fun r => allRatio g (e r) (idx j)) (cut j)
    unfold x
    rw [hs]
    exact overlapCode_rep g e d base (idx j) _ hz (cut j) k
  · intro j q
    rw [table_scalar_ratios a hp c hc j₀ j q]
    exact transitionRatioCode_rep g e idx base _ hz p j q (trans j q)

end Q473Plus.Effect.Payload
