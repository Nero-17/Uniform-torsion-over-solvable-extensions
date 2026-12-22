import Q473Plus.Effect.CoordinateCanonical
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential Opposite
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K))

def coordinateGenerators (M L : X.Modules)
    (d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c)
    {n : ℕ} (w : AlternatingSections M L n) : Prop :=
  ∀ (V : X.Opens) [Nonempty V], IsAffineOpen V →
    letI := (baseRing π V).toAlgebra
    ∀ (b : Basis (Fin n) Γ(X,V) (KaehlerDifferential K Γ(X,V))) (x : Fin n → Γ(X,V)),
      (∀ k, b k = D K Γ(X,V) (x k)) →
      ∃ f : SheafOfModules.over L V ≅ SheafOfModules.unit _,
        frameOfIso L V f = w.value V (fun k => d.d (X := op V) (x k))

theorem smooth_canonical_atlas [Smooth π] [X.IsSeparated] [Finite J]
    (U : J → X.Opens) (av : ∀ i, IsAffineOpen (U i)) (cover : iSup U = ⊤)
    (M L : X.Modules) (canonical : fixedCanonical π L)
    (d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base) M.val π.c) :
    letI := baseField π
    let n := finrank X.functionField (KaehlerDifferential K X.functionField)
    ∀ w : AlternatingSections M L n, coordinateGenerators π M L d w →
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
  intro n w gen
  obtain ⟨I,fin,W,ne,aff,cov,refineW,b,x,h,a,det⟩ := smooth_transitions π U av cover
  choose f frame using fun i => gen (W i) (aff i) (b i) (x i) (h i)
  exact ⟨I,fin,W,ne,aff,cov,refineW,b,x,h,a,
    coordinate_canonical π W aff (fun i j => (aff i).inf (aff j)) a cov M L canonical d w f x
      frame b h det,det⟩
end
end Q473Plus.Effect.Payload
