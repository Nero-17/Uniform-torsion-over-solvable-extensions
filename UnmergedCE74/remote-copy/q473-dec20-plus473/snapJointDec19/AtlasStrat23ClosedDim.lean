import AtlasStrat22Fibre
import AtlasAffinePiece

namespace Q473Plus.Effect.FiniteProof
open PrimeSpectrum AlgebraicGeometry Topology
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem atlas_closed_dim (S : Type) [CommRing S] (s : S) :
    topologicalKrullDim ↥((basicOpen s : Set (PrimeSpectrum S))ᶜ) =
      ringKrullDim (S ⧸ Ideal.span {s}) := by
  let q : Ideal S := Ideal.span {s}
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk q))
  have cj : IsClosedImmersion j :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hj : Set.range (comap (Ideal.Quotient.mk q)) =
      (basicOpen s : Set (PrimeSpectrum S))ᶜ := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    ext x
    change q ≤ x.asIdeal ↔ ¬ s ∉ x.asIdeal
    rw [not_not]
    exact Ideal.span_singleton_le_iff_mem _
  rw [← hj]
  let e := j.isEmbedding.toHomeomorph
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.symm.isHomeomorph).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (S ⧸ q))

theorem atlasStrat23FibreRing (A K B : Type) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.FiniteType A B]
    (inj : Function.Injective (algebraMap A B)) (b : B) (hb : b ≠ 0)
    (r : A) (hr : r ≠ 0) {n : ℕ} (pos : 0 < n)
    (dim : ringKrullDim (B ⊗[A] K) ≤ n) :
    ∃ a : A, a ≠ 0 ∧ r ∣ a ∧ n.pred < n ∧
      ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
        ringKrullDim ((E ⊗[A] B) ⧸ Ideal.span {(1 : E) ⊗ₜ[A] b}) ≤ n.pred := by
  obtain ⟨a,ha,div,lt,h⟩ := atlasStrat22Fibre A K B inj b hb r hr pos dim
  refine ⟨a,ha,div,lt,?_⟩
  intro E _ _ he
  rw [← atlas_closed_dim]
  exact h E he

#print axioms atlas_closed_dim
#print axioms atlasStrat23FibreRing
end Q473Plus.Effect.FiniteProof
