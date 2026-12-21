import MarkingGraphEquivNative108
import MarkingFaithfulKernelNative109
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_fiber_transport110 [Fintype (V ≃ₗ[ZMod 3] W)]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
      (z : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V) → K),
      ∃ e : (V ≃ₗ[ZMod 3] W) ≃
        ↥{y : MarkingPair104 V W Ω |
          (fun i => algebraMap K Ω (z i)) = finiteMoments94 a y.1 y.2},
      (∀ p, (e p).val = (p,a p)) ∧
      (∀ g p, diagonalGal104 σ g (e p).val = (e (p.trans (σ g))).val) ∧
      (∀ p g u, diagonal104 (e p).val u = diagonalGal104 σ g (e p).val ↔
        u = markingRep109 σ p g) := by
  obtain ⟨a,z,e,hp,hg,hu⟩ := marking_fiber_equiv108 b σ cont
  refine ⟨a,z,e,hp,hg,?_⟩
  intro p g u
  have h : diagonal104 (e p).val (markingRep109 σ p g) = diagonalGal104 σ g (e p).val := by
    rw [hu, marking_rep_transport109, hg]
  exact ⟨fun he => (diagonal_laws104 (e p).val u _).2.2 (he.trans h.symm),
    fun he => he.symm ▸ h⟩

#print axioms marking_fiber_transport110
end Q473Plus.Lie.Grid.Model
