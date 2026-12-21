import MarkingFiniteOrbitNative94
import MarkingMomentsNative93
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

theorem marking_finite_point94
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ (a φ : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
      (z : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V) → K),
      (∀ p, (Algebra.ofId K Ω).comp (MvPolynomial.aeval z) =
        MvPolynomial.aeval (finiteMoments94 a p (φ p))) ∧
      ∀ p q v w, finiteMoments94 a p v = finiteMoments94 a q w ↔
        ∃ u, markingRight90 p u = q ∧ shiftFree91 v u = w := by
  obtain ⟨a,φ,z,_,shift,hz⟩ := marking_moments93 b σ cont
  refine ⟨a,φ,(fun j => z (List.ofFn j.2)),?_,finite_orbit94 a shift⟩
  intro p
  ext j
  simp only [AlgHom.comp_apply,MvPolynomial.aeval_X]
  exact hz p (List.ofFn j.2)

#print axioms marking_finite_point94
end Q473Plus.Lie.Grid.Model
