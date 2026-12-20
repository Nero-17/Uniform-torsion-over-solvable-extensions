import AtlasActiveCover
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem atlasTwoCovers {k : Type} [Field k] (a : Ranked k)
    (good : a.family.FibreAt ℂ)
    {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (V : κ → a.family.B.Opens) (W : κ → Closeds a.family.B)
    (total : ∀ x : a.family.X, x ∈ a.family.total ↔ ∃ i, x ∈ U i ∧ x ∈ Z i)
    (base : ∀ b : a.family.B, b ∈ a.family.base ↔ ∃ i, b ∈ V i ∧ b ∈ W i)
    (piece : ∀ (Y : Scheme.{0}) (j : Y ⟶ a.family.X), IsImmersion j →
      Set.range j ⊆ a.family.total ∩ a.family.π ⁻¹' a.family.base →
      (∀ b, topologicalKrullDim ↥((j ≫ a.family.π) ⁻¹' {b}) < a.r) →
      ∀ c : Ranked k, c.family = ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
          a.family.base,Set.univ⟩ → c.r = a.r → c.d = a.d → ComplexPromised c →
        ∃ n, Tree c n) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  let A : ι × κ → a.family.X.Opens := fun i => U i.1 ⊓ (a.family.π ⁻¹ᵁ (V i.2))
  let B : ι × κ → Closeds a.family.X := fun i =>
    ⟨(Z i.1 : Set ↥a.family.X) ∩ a.family.π ⁻¹' (W i.2 : Set ↥a.family.B),
      (Z i.1).isClosed.inter ((W i.2).isClosed.preimage a.family.π.continuous)⟩
  refine atlasActiveCover a good A B ?_ piece
  intro x
  constructor
  · rintro ⟨hx,hb⟩
    obtain ⟨i,hi,hz⟩ := (total x).mp hx
    obtain ⟨j,hj,hw⟩ := (base (a.family.π x)).mp hb
    exact ⟨(i,j),⟨hi,hj⟩,hz,hw⟩
  · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,hz,hw⟩
    exact ⟨(total x).mpr ⟨i,hi,hz⟩,(base (a.family.π x)).mpr ⟨j,hj,hw⟩⟩
#print axioms atlasTwoCovers
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
