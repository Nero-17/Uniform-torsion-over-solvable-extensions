import s04_1010_power_fiber_transport
import s04_1010_stage_bad_extensions
import s04_1010_base_sample_iff
import Q473Plus.Effect.Fibre

namespace Q473.CE74
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology
open Q473Plus.Effect Q473Plus.Effect.Payload Q473Plus.Effect.Payload.GeometricFamily

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem s04_1010_projection_bound_conditional {K : Type} [Field K]
    (F : GeometricFamily K) [GeometricallyIntegral F.π] [Smooth F.π]
    (r : ℕ) (_hr : 0 < r)
    (constantDim : ∀ {L : Type} [Field L] (b : Spec (CommRingCat.of L) ⟶ F.B),
      topologicalKrullDim ↥(pullback F.π b) = r)
    (n : ℕ) (Zn : Set (F.powers.W n)) (hc : IsClosed Zn) (hp : Zn ≠ Set.univ)
    (cover : {y : F.powers.W n | ∃ z : Spec (CommRingCat.of K) ⟶ F.powers.W n,
      z ≫ F.powers.q n ≫ F.t = 𝟙 _ ∧ z (IsLocalRing.closedPoint K) = y} ⊆ Zn) :
    ∃ Z : ∀ i, Set (F.powers.W i), Z n = Zn ∧
      (∀ i ≤ n, IsClosed (Z i) ∧ (Z i)ᶜ.Nonempty) ∧
      (∀ i < n, (Z i)ᶜ = F.powers.p i '' (Z (i+1))ᶜ ∧ IsOpen (Z i)ᶜ ∧
        ∀ y ∈ (Z i)ᶜ,
          let B := (F.powers.p i).fiberι y ⁻¹' Z (i+1)
          IsClosed B ∧ B ≠ Set.univ ∧ topologicalKrullDim B < r) ∧
      ∀ (N : ℕ) (M : ℕ → ℕ),
        (∀ k, (F.powers.basePart (fun j => (Z j)ᶜ)).occurs k → k ≤ N) →
        (∀ i < n, ∀ k, (F.powers.fibrePart (fun j => (Z j)ᶜ) i).occurs k → k ≤ M i) →
        ∀ k, F.occurs k → k ≤ projectionBound N M n := by
  obtain ⟨Z, hz, hclosed, hdrop⟩ :=
    Open1010.descend_powers F r constantDim n Zn hc hp
  refine ⟨Z, hz, hclosed, hdrop, ?_⟩
  rintro N M hbase hfibre k ⟨b, hb, ⟨s⟩⟩
  by_contra hlarge
  have exclude : ∀ i < n, ¬ (F.powers.fibrePart (fun j => (Z j)ᶜ) i).occurs k :=
    fun i hi ho => hlarge ((hfibre i hi k ho).trans (projectionBound_step N M hi))
  have top : ∀ a : Fin n → F.points b, (Ordered1010.fullStage F b n a).val
      (IsLocalRing.closedPoint K) ∈ Z n := by
    intro a
    rw [hz]
    apply cover
    refine ⟨(Ordered1010.fullStage F b n a).val, ?_, rfl⟩
    rw [← Category.assoc, (Ordered1010.fullStage F b n a).property]
    exact hb.1
  have hzero := Ordered1010.descend_zero F b Z hb s exclude top
  exact hlarge ((BaseSample1010.restrict_bound F Z N hbase k b hb hzero ⟨s⟩).trans
    (projectionBound_base N M n))

#print axioms s04_1010_projection_bound_conditional
end Q473.CE74
