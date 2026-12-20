import HilbertUniversalProject

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas HilbertGroup
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

variable {L R : Type} [Field L] {n r : ℕ}
    {X E P : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {orbit : Query R (Fin n ⊕ Fin n)}
    (D : HilbertReal24Frames u U L R n r orbit) (p : Spec (.of L) ⟶ X)

noncomputable def pointOnUniversalFibre473 (x : Point u p) : Spec (.of L) ⟶ pullback u p :=
  pullback.lift x.val (𝟙 _) (x.property.trans (Category.id_comp p).symm)

theorem actualChartAction473 {q : P ⟶ X}
    (i : LiftAt (U := U) p → (E ⟶ P)) (hi : ∀ k, i k ≫ q = u)
    (a : pullback u u ⟶ E) (ha : a ≫ u = pullback.fst u u ≫ u)
    (pull : ∀ {A B : Scheme.{0}}, (A ⟶ B) → (D.V B →ₗ[L] D.V A))
    (scalar : D.V (Spec (.of L)) →ₗ[L] L)
    (free : ∀ x : Point u p, ∃ s, scalar (pull (pointOnUniversalFibre473 p x) s) ≠ 0)
    (project : {f : (Fin r → L) →ₗ[L] L // f ≠ 0} → Point q p)
    (onto : Function.Surjective project)
    (fibres : ∀ f g, project f = project g ↔ ∃ c : Lˣ, ∀ v, f.val v = (c : L) * g.val v)
    (realize : ∀ k x, project (evaluationChange (D.liftedFrame p k)
      (D.sampleEvaluation p pull scalar (pointOnUniversalFibre473 p x) (free x))) =
      embeddedPoint473 (i k) (hi k) x)
    (k l : LiftAt (U := U) p) :
    ∃ e : Point q p ≃ Point q p,
      (∀ f, e (project f) = project (evaluationChange (D.transitionAt p k l) f)) ∧
      ∀ x y z : Point q p,
        graphTriple24 (embeddedPair473 (i k) (hi k)) (a ≫ i k) x y z ↔
        graphTriple24 (embeddedPair473 (i l) (hi l)) (a ≫ i l) (e x) (e y) (e z) := by
  choose action act using projectiveEvaluationAction473 project onto fibres
  exact ⟨action (D.transitionAt p k l), act _, D.transitionAt_evaluation_graph p i hi a ha
    action (fun x => D.sampleEvaluation p pull scalar (pointOnUniversalFibre473 p x) (free x))
    project realize act k l⟩

end Q473Plus.Effect.Payload.HilbertReal24Frames
