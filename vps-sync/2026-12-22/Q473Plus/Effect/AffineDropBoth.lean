import Q473Plus.Effect.AffineDrop
import Q473Plus.Effect.SpecFiberDim
import Q473Plus.Effect.OpenImage
namespace Q473Plus.Effect.Payload.GeometricFamily
open PrimeSpectrum AlgebraicGeometry CategoryTheory
open scoped TensorProduct
variable {A S k : Type} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
    [Algebra A S] [Algebra.FiniteType A S] [Field k]
set_option maxHeartbeats 700000
theorem affine_drop_both (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (inj : Function.Injective (algebraMap A S)) (s : S) (hs : s ≠ 0) (r : A)
    (hd : algebraMap A S r ∣ s)
    (t : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k))
    (base : Set (Spec (CommRingCat.of A))) (total : Set (Spec (CommRingCat.of S)))
    (n : ℕ) (dim : ringKrullDim (S ⊗[A] K) ≤ n) :
    let F := affineSource (CommRingCat.ofHom (algebraMap A S)) t base total
    ∃ a : A, a ≠ 0 ∧
      let G := F.overHitComplement (basicOpen (s * algebraMap A S a)) (basicOpen (r*a))
      (∀ b, topologicalKrullDim ↥(G.π ⁻¹' {b}) < n) ∧
      ∀ le : basicOpen (s * algebraMap A S a) ≤ F.π ⁻¹ᵁ basicOpen (r*a),
        ∀ b, topologicalKrullDim ↥((F.openImage (basicOpen (s * algebraMap A S a)) (basicOpen (r*a)) le).π ⁻¹' {b}) ≤ n := by
  intro F
  obtain ⟨c,hc,bound⟩ := spread_dimension A K S
  obtain ⟨a,ha,div,bd⟩ := uniform_drop A K S inj s hs c hc
  refine ⟨a,ha,?_,?_⟩
  case refine_2 =>
    intro le b
    let U : F.X.Opens := basicOpen (s * algebraMap A S a)
    let V : F.B.Opens := basicOpen (r*a)
    let g := F.π.resLE V U le
    have inside (x : ↥(g ⁻¹' {b})) : U.ι x.val ∈ F.π ⁻¹' {V.ι b} := by
      change F.π (U.ι x.val) = V.ι b
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.resLE_comp_ι F.π le, Scheme.Hom.comp_apply,
        show g x.val = b from x.property]
    refine le_trans ((U.ι.isOpenEmbedding.isInducing.comp Topology.IsInducing.subtypeVal).codRestrict inside).topologicalKrullDim_le ?_
    let p : PrimeSpectrum A := V.ι b
    refine (Q473Plus.Dominance.spec_fiber_dim A S p).le.trans ((bound p.asIdeal.ResidueField ?_).trans dim)
    intro he
    have hb : p ∈ basicOpen (r*a) := b.property
    rw [basicOpen_mul] at hb
    exact hb.2 (p.asIdeal.mem_of_dvd div (Ideal.algebraMap_residueField_eq_zero.mp he))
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
#print axioms affine_drop_both
end Q473Plus.Effect.Payload.GeometricFamily
