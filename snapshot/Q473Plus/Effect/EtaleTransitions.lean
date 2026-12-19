import Q473Plus.Effect.EtaleFrame
import Q473Plus.Effect.JacobianTransitions
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}
  {X : Scheme.{0}} [IsIntegral X] {J : Type}

def etaleRestriction (K R S F : Type) [Field K] [CommRing R] [CommRing S] [Field F]
    [Algebra K R] [Algebra K S] [Algebra R F] [Algebra S F] : Prop :=
  ∃ (_ : Algebra R S) (_ : IsScalarTower K R S) (_ : IsScalarTower R S F),
    Algebra.FormallyEtale R S

theorem etale_transitions (U : J → X.Opens) (p : X) (hp : ∀ i, p ∈ U i)
    (e : X.presheaf.stalk p ≃+* F)
    (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    [∀ i, Algebra (R i) F] [∀ i, IsScalarTower K (R i) F] [∀ i, IsFractionRing (R i) F]
    (b : ∀ i, Basis (Fin n) (R i) (KaehlerDifferential K (R i)))
    (x : ∀ i, Fin n → R i) (h : ∀ i k, b i k = D K (R i) (x i k))
    (res : ∀ i j,
      letI := (e.toRingHom.comp (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩).hom).toAlgebra
      ∃ (_ : Algebra K Γ(X,U i ⊓ U j)) (_ : IsScalarTower K Γ(X,U i ⊓ U j) F)
        (_ : IsFractionRing Γ(X,U i ⊓ U j) F),
        etaleRestriction K (R i) Γ(X,U i ⊓ U j) F ∧
        etaleRestriction K (R j) Γ(X,U i ⊓ U j) F) :
    ∃ a : Transitions U, ∀ i j, e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ (a.val i j)) =
      (overlapBasis F (nonZeroDivisors (R j)) (b j)).det
        (overlapBasis F (nonZeroDivisors (R i)) (b i)) := by
  refine jacobian_transitions U p hp e (fun i => overlapBasis F (nonZeroDivisors (R i)) (b i))
    (fun i k => algebraMap (R i) F (x i k))
    (fun i => overlapBasis_D F (nonZeroDivisors (R i)) (b i) (x i) (h i)) ?_
  intro i j
  let _ := (e.toRingHom.comp (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩).hom).toAlgebra
  obtain ⟨_,_,_,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩ := res i j
  obtain ⟨u,hu⟩ := etaleFrame_regular Γ(X,U i ⊓ U j) F (b j) (x j) (h j) (b i) (x i) (h i)
  refine ⟨u,?_⟩
  rw [differential_jacobian _ _ _ (overlapBasis_D F (nonZeroDivisors (R i)) (b i) (x i) (h i))]
  exact hu
end
end Q473Plus.Effect.Payload
