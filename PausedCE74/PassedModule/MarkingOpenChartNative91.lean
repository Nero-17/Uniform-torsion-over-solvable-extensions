import MarkingOpenPointNative91
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_open_chart91
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ)
    {ι : Type} (Q : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω) → ι → Ω)
    (diag : ∀ p u v, Q (markingRight90 p u) (shiftFree91 v u) = Q p v)
    (gal : ∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W) v i,
      Q (p.trans (σ g)) (postFree91 g g.injective v) i = g (Q p v i)) 
    (equations : Set (MvPolynomial ι K))
    (vanish : ∀ p v, ∀ f ∈ equations, MvPolynomial.aeval (Q p v) f = 0) :
    ∃ z : ι → K, (∀ f ∈ equations, MvPolynomial.aeval z f = 0) ∧
      ∀ p, ∃ v, ∀ i, algebraMap K Ω (z i) = Q p v i := by
  obtain ⟨φ,z,hz⟩ := marking_open_point91 b σ cont Q diag gal
  refine ⟨z,?_,fun p => ⟨φ p,hz p⟩⟩
  have eq : (Algebra.ofId K Ω).comp (MvPolynomial.aeval z) =
      MvPolynomial.aeval (Q b (φ b)) := by
    ext i
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact hz b i
  intro f hf
  apply (algebraMap K Ω).injective
  rw [map_zero]
  exact (DFunLike.congr_fun eq f).trans (vanish b (φ b) f hf)

#print axioms marking_open_chart91
end Q473Plus.Lie.Grid.Model
