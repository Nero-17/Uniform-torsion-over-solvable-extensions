import Q473Plus.Effect.CoordinateGenerators
import Q473Plus.Effect.RankMatches
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K] [CharZero K]
  (π : X ⟶ Spec (CommRingCat.of K))

theorem canonical_transition_atlas [Smooth π] [X.IsSeparated] [Finite J]
    (U : J → X.Opens) (av : ∀ i, IsAffineOpen (U i)) (cover : iSup U = ⊤)
    (L : X.Modules) (canonical : fixedCanonical π L) :
    letI := baseField π
    let n := finrank X.functionField (KaehlerDifferential K X.functionField)
    ∃ (I : Type) (_ : Finite I) (W : I → X.Opens) (_ : ∀ i, Nonempty (W i))
      (aff : ∀ i, IsAffineOpen (W i)), iSup W = ⊤ ∧ (∀ i, ∃ j, W i ≤ U j) ∧
      letI : ∀ i, Algebra K Γ(X,W i) := fun i => (baseRing π (W i)).toAlgebra
      letI : ∀ i, IsScalarTower K Γ(X,W i) X.functionField := fun _ => affine_base_tower π
      letI : ∀ i, IsFractionRing Γ(X,W i) X.functionField :=
        fun i => functionField_isFractionRing_of_isAffineOpen X _ (aff i)
      letI : ∀ i j, Nonempty (W i ⊓ W j : X.Opens) := fun _ _ => affine_meet_nonempty
      ∃ (b : ∀ i, Basis (Fin n) Γ(X,W i) (KaehlerDifferential K Γ(X,W i)))
        (x : ∀ i, Fin n → Γ(X,W i)), (∀ i k, b i k = D K Γ(X,W i) (x i k)) ∧
        ∃ a : Transitions W, fixedCanonical π a.line ∧
          ∀ i j, X.germToFunctionField (W i ⊓ W j) (a.val i j) =
            (overlapBasis X.functionField (nonZeroDivisors Γ(X,W j)) (b j)).det
              (overlapBasis X.functionField (nonZeroDivisors Γ(X,W i)) (b i)) := by
  let _ := baseField π
  have hc := canonical
  obtain ⟨line,n,M,dim,⟨d,hd⟩,_,w,hw⟩ := hc
  have eq := rank_matches π n dim
  subst n
  exact smooth_canonical_atlas π U av cover M L canonical d w
    (coordinate_generators π d hd w hw line)
end
end Q473Plus.Effect.Payload
