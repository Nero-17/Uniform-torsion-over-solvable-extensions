import AtlasSection29Change
import AtlasSection29Anchor
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4200
theorem projectiveRows30 {K L R : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra L R] {X : Scheme.{0}} [IsIntegral X]
    [Algebra L X.functionField] [Algebra R X.functionField] [IsScalarTower L R X.functionField]
    {b c r : ℕ} (g : X ⟶ projective (Fin b)) (k : live g) (i : Fin r → live g)
    (s : Γ(X, projectiveOpen g k)) (t : ∀ j, Γ(X, projectiveOpen g (i j)))
    [Nonempty (X.basicOpen s)] [∀ j, Nonempty (X.basicOpen (t j))]
    (z : Fin c → L) (x : Fin (b+1) → R) (y : Fin r → Fin (b+1) → X.functionField)
    (P : Fin r → Formula K (Fin b ⊕ Fin c))
    (ha : ∀ q : live g, algebraMap R X.functionField (x q.val.succ) = projectiveBasicValue28 g k s q)
    (hy : ∀ j (q : live g), y j q.val.succ = projectiveBasicValue28 g (i j) (t j) q)
    (zero : ∀ l : Fin b, (¬ ∃ q : live g, q.val = l) →
      algebraMap R X.functionField (x l.succ) = 0 ∧ ∀ j, y j l.succ = 0)
    (inv : ∀ j, y j 0 * chartExpression (fun l : Fin b => y j l.succ)
        (specializeGraphParameter z (P j)) = 1) :
    let u := (principalTransition28 (fun j => (i j).val) P (fun _ => .coeff 1)
      (fun _ => .coeff 1)).anchor28 Fin.succ (fun j => (i j).val)
    let a := fun v : Formula K (Fin (b+1) ⊕ Fin c) =>
      algebraMap R X.functionField (chartExpression x (specializeGraphParameter z v))
    (∀ j l, a (u.Y j l) ≠ 0) ∧ (∀ j l, y j l * a (u.Y j l) = a (u.X j l)) ∧
    (∀ j, a (u.W j) ≠ 0) ∧
    (∀ j, (pivots g (i j) : X.functionField) * a (u.W j) = (pivots g k : X.functionField)) ∧
    (∀ j, ((pivots g (i j) : X.functionField) / (pivots g k : X.functionField)) *
      a (u.W j) = a (u.Z j)) := by
  obtain ⟨nz,changeChart⟩ := projectiveRows29 g k i s t
    (fun l => algebraMap R X.functionField (x l.succ)) (fun j l => y j l.succ) ha hy zero
  obtain ⟨hn,he⟩ := principalTransition28_eval z x (fun j => (i j).val) P
    (fun _ => .coeff 1) (fun _ => .coeff 1) y nz changeChart inv
  refine ⟨hn,he,?_⟩
  exact projectiveAnchor28 g i k (principalTransition28 (fun j => (i j).val) P
    (fun _ => .coeff 1) (fun _ => .coeff 1)) Fin.succ z x (algebraMap R X.functionField)
    (fun q => (ha q).trans (projectiveBasicRestrict28 g k s q))
#print axioms projectiveRows30
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
