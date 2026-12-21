import MarkingGraphOrbitNative90
import MarkingConjugateNative90
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_quotient_point90
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ)
    {ι : Type} (Q : (V ≃ₗ[ZMod 3] W) → ((V ≃ₗ[ZMod 3] V) → Ω) → ι → Ω)
    (diag : ∀ p u (v : (V ≃ₗ[ZMod 3] V) → Ω), Q (markingRight90 p u) (fun x => v (u*x)) = Q p v)
    (gal : ∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W) (v : (V ≃ₗ[ZMod 3] V) → Ω) i,
      Q (p.trans (σ g)) (fun x => g (v x)) i = g (Q p v i)) :
    ∃ (φ : (V ≃ₗ[ZMod 3] W) → (V ≃ₗ[ZMod 3] V) → Ω) (z : ι → K),
      (∀ p u, (∀ x, φ p (x * u) = φ p x) → u = 1) ∧
      (∀ p i, algebraMap K Ω (z i) = Q p (φ p) i) ∧
      (∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W) x, φ (p.trans (σ g)) x = g (φ p x)) := by
  obtain ⟨φ,desc,shift,free,_⟩ := level_three_marking90 b σ cont
  have same (p : V ≃ₗ[ZMod 3] W) : Q p (φ p) = Q b (φ b) := by
    obtain ⟨u,⟨hr,hs⟩,_⟩ := marking_graph_orbit90 b φ shift b p
    exact (congrArg₂ Q hr.symm (funext hs)).trans (diag b u (φ b))
  have fixed (i : ι) (g : Γ) : g (Q b (φ b) i) = Q b (φ b) i := by
    rw [← gal, ← funext (desc g b), same]
  have coordinate (i : ι) : ∃ z : K, algebraMap K Ω z = Q b (φ b) i := by
    have mem : Q b (φ b) i ∈ (⊥ : IntermediateField K Ω) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K Ω)]
      exact fun g => fixed i g.val
    exact mem
  choose z hz using coordinate
  refine ⟨φ,z,free,?_,desc⟩
  intro p i
  exact (hz i).trans (congrFun (same p).symm i)

#print axioms marking_quotient_point90
end Q473Plus.Lie.Grid.Model
