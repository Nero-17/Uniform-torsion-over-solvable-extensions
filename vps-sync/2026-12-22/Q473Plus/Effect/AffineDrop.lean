import Q473Plus.Effect.UniformDrop
import Q473Plus.Effect.AffineImageIso
namespace Q473Plus.Effect.Payload.GeometricFamily
open PrimeSpectrum AlgebraicGeometry CategoryTheory
open scoped TensorProduct
variable {A S k : Type} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Algebra A S] [Algebra.FiniteType A S] [Field k]
set_option maxHeartbeats 700000
theorem affine_drop (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (inj : Function.Injective (algebraMap A S)) (s : S) (hs : s ≠ 0) (r : A)
    (hd : algebraMap A S r ∣ s)
    (t : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k))
    (base : Set (Spec (CommRingCat.of A))) (total : Set (Spec (CommRingCat.of S)))
    (n : ℕ) (dim : ringKrullDim (S ⊗[A] K) ≤ n) :
    let F := affineSource (CommRingCat.ofHom (algebraMap A S)) t base total
    ∃ a : A, a ≠ 0 ∧
      let G := F.overHitComplement (basicOpen (s * algebraMap A S a)) (basicOpen (r*a))
      ∀ b, topologicalKrullDim ↥(G.π ⁻¹' {b}) < n := by
  intro F
  obtain ⟨a,ha,_,bd⟩ := uniform_drop A K S inj s hs 1 one_ne_zero
  refine ⟨a,ha,?_⟩
  have eq : (basicOpen (s * algebraMap A S a) : F.X.Opens) =
      basicOpen s ⊓ F.π ⁻¹ᵁ basicOpen (r*a) := by
    rw [basicOpen_mul,basicOpen_mul]
    ext x
    change x ∈ basicOpen s ∧ x ∈ basicOpen (algebraMap A S a) ↔
      x ∈ basicOpen s ∧ F.π x ∈ basicOpen r ∧ F.π x ∈ basicOpen a
    exact ⟨fun h => ⟨h.1,principal_le (CommRingCat.ofHom (algebraMap A S)) r s hd h.1,h.2⟩,
      fun h => ⟨h.1,h.2.2⟩⟩
  rw [eq]
  apply hit_dim_from_restricted
  intro b hb
  have mem : (b : PrimeSpectrum A) ∈ basicOpen a := by
    rw [basicOpen_mul] at hb
    exact hb.2
  exact lt_of_lt_of_le (bd b mem) dim
#print axioms affine_drop
end Q473Plus.Effect.Payload.GeometricFamily
