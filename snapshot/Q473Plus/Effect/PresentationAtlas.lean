import Q473Plus.Effect.InverseProjector
import Q473Plus.Effect.ChartEnumeration
namespace Q473Plus.Effect.Payload
open Matrix LineProjector
variable {K R M : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
  [AddCommGroup M] [Module R M] [Module.Invertible R M] {n k l : ℕ}

/-- Runtime arguments are the affine generators and the relation matrix. -/
def presentationAtlas [DecidableEq R] [Encodable K] (x : Fin l → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (B : Matrix (Fin n) (Fin k) R)
    (presented : ∃ q : (Fin n → R) →ₗ[R] M, Function.Surjective q ∧
      LinearMap.range B.mulVecLin = LinearMap.ker q) :
    {P : Matrix (Fin n) (Fin n) R //
      LineProjector P ∧ Nonempty (M ≃ₗ[R] LinearMap.range P.mulVecLin) ∧
      Ideal.span (Set.range fun i : surviving P => P i i) = ⊤ ∧
      ∀ i : surviving P, P i i ≠ 0} := by
  have hit : ∃ X : Matrix (Fin k) (Fin n) R, B * X * B = B := by
    obtain ⟨q,s,h⟩ := presented
    exact matrix_inner_inverse B q s h
  let X := scanInverse (chartEnum (K := K) x) (chartEnum_onto x full) B hit
  refine ⟨1 - B * X.val,?_⟩
  obtain ⟨q,s,h⟩ := presented
  obtain ⟨proj,e⟩ := inverse_projector B X.val X.property q s h
  exact ⟨proj,e,proj.surviving_cover,fun i => (Finset.mem_filter.mp i.property).2⟩

theorem diagonal_local_frame {P : Matrix (Fin n) (Fin n) R} (h : LineProjector P)
    (i : Fin n) (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away (P i i) S] :
    Nonempty (S ≃ₗ[S] LinearMap.range (P.map (algebraMap R S)).mulVecLin) := by
  have u : IsUnit (algebraMap R S (P i i)) :=
    IsLocalization.map_units S (⟨P i i,Submonoid.mem_powers _⟩ : Submonoid.powers (P i i))
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv'.mp u
  exact ⟨(h.transport (algebraMap R S)).frame i v hv⟩
end Q473Plus.Effect.Payload
