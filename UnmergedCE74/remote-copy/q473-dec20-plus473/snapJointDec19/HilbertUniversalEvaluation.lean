import HilbertUniversalTransport
import HilbertReal24FromSamples

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas HilbertGroup
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

variable {L R : Type} [Field L] {n r : ℕ}

noncomputable def evaluationChange {A B : Type} [AddCommGroup A] [Module L A]
    [AddCommGroup B] [Module L B] (g : A ≃ₗ[L] B)
    (f : {f : A →ₗ[L] L // f ≠ 0}) : {f : B →ₗ[L] L // f ≠ 0} :=
  ⟨f.val.comp g.symm.toLinearMap, by
    intro h
    apply f.property
    ext x
    simpa using DFunLike.congr_fun h (g x)⟩

variable {X E P : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {orbit : Query R (Fin n ⊕ Fin n)}
    (D : HilbertReal24Frames u U L R n r orbit) (p : Spec (.of L) ⟶ X)

noncomputable def sampleEvaluation
    (pull : ∀ {A B : Scheme.{0}}, (A ⟶ B) → (D.V B →ₗ[L] D.V A))
    (scalar : D.V (Spec (.of L)) →ₗ[L] L)
    (x : Spec (.of L) ⟶ pullback u p)
    (baseFree : ∃ s, scalar (pull x s) ≠ 0) :
    {f : D.V (pullback u p) →ₗ[L] L // f ≠ 0} :=
  ⟨scalar.comp (pull x), by
    obtain ⟨s, hs⟩ := baseFree
    intro h
    exact hs (DFunLike.congr_fun h s)⟩

theorem sampleEvaluation_apply
    (pull : ∀ {A B : Scheme.{0}}, (A ⟶ B) → (D.V B →ₗ[L] D.V A))
    (scalar : D.V (Spec (.of L)) →ₗ[L] L)
    (x : Spec (.of L) ⟶ pullback u p)
    (baseFree : ∃ s, scalar (pull x s) ≠ 0)
    (k : LiftAt (U := U) p) (v : Fin r → L) :
    (evaluationChange (D.liftedFrame p k)
      (D.sampleEvaluation p pull scalar x baseFree)).val v =
      scalar (pull x ((D.liftedFrame p k).symm v)) := rfl

theorem transitionAt_evaluation (k l : LiftAt (U := U) p)
    (f : {f : D.V (pullback u p) →ₗ[L] L // f ≠ 0}) :
    evaluationChange (D.transitionAt p k l) (evaluationChange (D.liftedFrame p k) f) =
      evaluationChange (D.liftedFrame p l) f := by
  apply Subtype.ext
  ext v
  simp [evaluationChange, transitionAt]

theorem transitionAt_evaluation_graph {q : P ⟶ X}
    (i : LiftAt (U := U) p → (E ⟶ P)) (hi : ∀ k, i k ≫ q = u)
    (a : pullback u u ⟶ E) (ha : a ≫ u = pullback.fst u u ≫ u)
    (onPoints : ((Fin r → L) ≃ₗ[L] (Fin r → L)) → (Point q p ≃ Point q p))
    (eval : Point u p → {f : D.V (pullback u p) →ₗ[L] L // f ≠ 0})
    (project : {f : (Fin r → L) →ₗ[L] L // f ≠ 0} → Point q p)
    (realize : ∀ k x, project (evaluationChange (D.liftedFrame p k) (eval x)) =
      embeddedPoint473 (i k) (hi k) x)
    (act : ∀ g f, onPoints g (project f) = project (evaluationChange g f))
    (k l : LiftAt (U := U) p) (x y z : Point q p) :
    graphTriple24 (embeddedPair473 (i k) (hi k)) (a ≫ i k) x y z ↔
      graphTriple24 (embeddedPair473 (i l) (hi l)) (a ≫ i l)
        (onPoints (D.transitionAt p k l) x) (onPoints (D.transitionAt p k l) y)
        (onPoints (D.transitionAt p k l) z) := by
  refine embeddedGraph473_transport (i k) (i l) (hi k) (hi l) a ha _ ?_ x y z
  intro w
  rw [← realize k w, ← realize l w, act, D.transitionAt_evaluation]

end Q473Plus.Effect.Payload.HilbertReal24Frames
