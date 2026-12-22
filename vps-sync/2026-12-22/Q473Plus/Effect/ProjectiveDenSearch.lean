import Q473Plus.Effect.ProjectiveDenCheck
namespace Q473Plus.Effect.Payload
open Atlas CategoryTheory AlgebraicGeometry
variable {K I J : Type} [Field K] [Encodable K] [DecidableEq K] [Fintype J] [Encodable J] {n m : ℕ}

def projectiveDenSearch (E : List (Formula K (Fin n))) (ok : ValidJacobianInput E)
    (idx : J → Fin n) (D : Fin m → Fin n) (cut : J → Formula K (Fin n))
    (p : J → J → FractionPair K n)
    (hit : ∀ i, ∃ c, projectiveDenCheck E ok idx D cut p i c = true) (i : J) :
    ℕ × (J → Formula K (Fin (m+1))) :=
  let c := (scanDenCode (projectiveDenCheck E ok idx D cut p i) (hit i)).val
  (c.1,fun q => (c.2.2 q).1)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 1800 in
theorem projectiveDenSearch_correct {X : Scheme.{0}} [IsIntegral X] [DecidableEq X.functionField]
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
    (j₀ : J) :
    letI := baseField π
    letI : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
    letI : ∀ j : live g, Algebra K Γ(X,projectiveOpen g j) :=
      fun j => (baseRing π (projectiveOpen g j)).toAlgebra
    let s := fun j => chartExpression (fun k => allRatio g (e k) (idx j)) (cut j)
    let x := fun j => (Fin.cons (X.germToFunctionField _ (s j))⁻¹
      (fun k => X.germToFunctionField _ (projectiveRatio g (d k) (idx j))) :
      Fin (m+1) → X.functionField)
    let h := fun j => pivots g (idx j)
    let t := tableScalars c j₀ (table_nonzero a hp c hc j₀)
    let indices := fun j => e.symm (idx j).val
    let D := fun k => e.symm (d k).val
    ∀ (A : J → Subalgebra K X.functionField)
      (coord : ∀ q, A q = Algebra.adjoin K (Set.range (x q)))
      (exist : ∀ i, ∃ f δ, denominatorSpec A h t i f δ),
    ∃ hit : ∀ i, ∃ w, projectiveDenCheck E ok indices D cut p i w = true, ∀ i,
      let out := projectiveDenSearch E ok indices D cut p hit i
      let data := (searchDenominator x A h t i coord (exist i)).val
      out.1 = data.2 ∧ ∀ q, chartExpression (x q) (out.2 q) =
        (data.1 : X.functionField) * (h q : X.functionField)^data.2 := by
  intro s x h t indices D A coord exist
  let _ := baseField π
  choose hit spec using fun i => scanDenCode_agrees x A h t i coord (exist i)
    (projectiveDenCheck E ok indices D cut p i)
    (projectiveDenCheck_eq π g e d base E ok rel idx cut p a hp c hc trans j₀ i)
  refine ⟨hit,fun i => ⟨(spec i).1.symm, fun q => ?_⟩⟩
  rw [(spec i).1,(spec i).2.1]
  exact (spec i).2.2 q

end Q473Plus.Effect.Payload
