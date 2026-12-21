import MarkingFreeNative91
import MarkingGraphOrbitNative90
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_open_point91
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ)
    {ι : Type} (Q : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω) → ι → Ω)
    (diag : ∀ p u v, Q (markingRight90 p u) (shiftFree91 v u) = Q p v)
    (gal : ∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W) v i,
      Q (p.trans (σ g)) (postFree91 g g.injective v) i = g (Q p v i)) :
    ∃ (φ : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω)) (z : ι → K),
      ∀ p i, algebraMap K Ω (z i) = Q p (φ p) i := by
  obtain ⟨φ,desc,shift⟩ := marking_free91 b σ cont
  have same (p : V ≃ₗ[ZMod 3] W) : Q p (φ p) = Q b (φ b) := by
    have hs (r : V ≃ₗ[ZMod 3] W) u x :
        (φ (markingRight90 r u)).val x = (φ r).val (u*x) := by
      rw [shift]
      rfl
    obtain ⟨u,⟨hr,_⟩,_⟩ := marking_graph_orbit90 b (fun r => (φ r).val) hs b p
    rw [← hr,shift,diag]
  have fixed (i : ι) (g : Γ) : g (Q b (φ b) i) = Q b (φ b) i := by
    rw [← gal, ← desc, same]
  have coordinate (i : ι) : ∃ z : K, algebraMap K Ω z = Q b (φ b) i := by
    have mem : Q b (φ b) i ∈ (⊥ : IntermediateField K Ω) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K Ω)]
      exact fun g => fixed i g.val
    exact mem
  choose z hz using coordinate
  refine ⟨φ,z,?_⟩
  intro p i
  exact (hz i).trans (congrFun (same p).symm i)

#print axioms marking_open_point91
end Q473Plus.Lie.Grid.Model
