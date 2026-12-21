import MarkingFinitePointNative94
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

open AlgebraicGeometry CategoryTheory

theorem marking_finite_spec94
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ (a φ : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
      (z : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V) → K),
      (∀ p, Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) z).toRingHom) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) (finiteMoments94 a p (φ p))).toRingHom)) ∧
      ∀ p q v w, finiteMoments94 a p v = finiteMoments94 a q w ↔
        ∃ u, markingRight90 p u = q ∧ shiftFree91 v u = w := by
  obtain ⟨a,φ,z,hz,sep⟩ := marking_finite_point94 b σ cont
  refine ⟨a,φ,z,?_,sep⟩
  intro p
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((Algebra.ofId K Ω).comp (MvPolynomial.aeval (R := K) z)).toRingHom) = _
  rw [hz p]

#print axioms marking_finite_spec94
end Q473Plus.Lie.Grid.Model
