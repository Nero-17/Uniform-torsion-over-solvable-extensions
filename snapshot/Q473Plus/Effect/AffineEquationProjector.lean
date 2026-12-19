import Q473Plus.Effect.EquationProjector
import Q473Plus.Effect.RechartBase
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Set Atlas LineProjector
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [IsDomain R] [Algebra K R]
  {n : ℕ} [DecidableEq R] [Encodable K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] {V : X.Opens} [Nonempty V]

def affineEquationProjector (av : IsAffineOpen V) (b : Γ(X,V) ≃+* R)
    (compat : ∀ a : K, b (baseRing π V a) = algebraMap K R a)
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs) :
    Σ m : ℕ, {P : Matrix (Fin (Fintype.card (powersetCard (Fin n) m)))
       (Fin (Fintype.card (powersetCard (Fin n) m))) R //
      topologicalKrullDim X = m ∧ topologicalKrullDim V = m ∧
      LineProjector P ∧
      Nonempty ((⋀[R]^m (KaehlerDifferential K R)) ≃ₗ[R] LinearMap.range P.mulVecLin) ∧
      Ideal.span (Set.range fun i : surviving P => P i i) = ⊤ ∧
      ∀ i : surviving P, P i i ≠ 0} := by
  have smooth : Algebra.Smooth K R := by
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K R))) := by
      rw [← rechart_base av b π compat]
      infer_instance
    exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  let A := equationProjector x full eqs rel
  have dv : topologicalKrullDim V = A.1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ av.isoSpec.hom.homeomorph.isHomeomorph).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X,V)).trans
        ((ringKrullDim_eq_of_ringEquiv b).trans A.2.property.1))
  refine ⟨A.1,A.2.val,?_,dv,A.2.property.2⟩
  let _ := baseField π
  obtain ⟨m,hm,tm⟩ := function_field_dimension π
  obtain ⟨l,hl,tl⟩ := affine_open_dimension π V av
  have e : m = l := Nat.cast_injective (tm.symm.trans tl)
  rw [hm,e,← hl,dv]
end Q473Plus.Effect.Payload
