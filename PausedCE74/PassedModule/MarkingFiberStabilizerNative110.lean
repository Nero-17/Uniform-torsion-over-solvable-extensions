import MarkingFiberTransportNative110
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_fiber_stabilizer110 [Fintype (V ≃ₗ[ZMod 3] W)]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
      (z : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V) → K),
      ∃ e : (V ≃ₗ[ZMod 3] W) ≃
        ↥{y : MarkingPair104 V W Ω |
          (fun i => algebraMap K Ω (z i)) = finiteMoments94 a y.1 y.2},
      (∀ p, (e p).val = (p,a p)) ∧
      (∀ g p, diagonalGal104 σ g (e p).val = (e (p.trans (σ g))).val) ∧
      (∀ y : ↥{y : MarkingPair104 V W Ω |
          (fun i => algebraMap K Ω (z i)) = finiteMoments94 a y.1 y.2},
        ∀ g : Γ, diagonalGal104 σ g y.val = y.val ↔ g ∈ σ.ker) := by
  obtain ⟨a,z,e,hp,hg,hu⟩ := marking_fiber_transport110 b σ cont
  refine ⟨a,z,e,hp,hg,?_⟩
  intro y g
  obtain ⟨p,rfl⟩ := e.surjective y
  have h := hu p g 1
  rw [(diagonal_laws104 (e p).val 1 1).1] at h
  rw [← marking_rep_ker109 σ p]
  change diagonalGal104 σ g (e p).val = (e p).val ↔ markingRep109 σ p g = 1
  exact ⟨fun he => (h.mp he.symm).symm, fun he => (h.mpr he.symm).symm⟩

#print axioms marking_fiber_stabilizer110
end Q473Plus.Lie.Grid.Model
