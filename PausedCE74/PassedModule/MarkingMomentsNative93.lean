import MarkingWeightedGalNative93
import MarkingOpenPointNative91
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

variable [Fintype (V ≃ₗ[ZMod 3] W)]

theorem marking_moments93
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
      (φ : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
      (z : List (V ≃ₗ[ZMod 3] V) → K),
      (∀ (g : Γ) (r : V ≃ₗ[ZMod 3] W), a (r.trans (σ g)) = postFree91 g g.injective (a r)) ∧
      (∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u) ∧
      ∀ p i, algebraMap K Ω (z i) =
        ∑ r : V ≃ₗ[ZMod 3] W, (i.map (a r).val).prod * (φ p).val (markingRelative93 p r) := by
  obtain ⟨a,desc,shift⟩ := marking_free91 b σ cont
  let weight := fun (r : V ≃ₗ[ZMod 3] W) (i : List (V ≃ₗ[ZMod 3] V)) =>
    (i.map (a r).val).prod
  have hw (g : Γ) (r : V ≃ₗ[ZMod 3] W) (i : List (V ≃ₗ[ZMod 3] V)) :
      weight (r.trans (σ g)) i = g (weight r i) := by
    unfold weight
    rw [desc]
    induction i with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.prod_cons,map_mul]
      exact congrArg (fun y => g ((a r).val x) * y) ih
  obtain ⟨φ,z,hz⟩ := marking_open_point91 b σ cont (markingWeighted93 weight)
    (marking_weighted_diag93 weight) (marking_weighted_gal93 σ weight hw)
  exact ⟨a,φ,z,desc,shift,hz⟩

#print axioms marking_moments93
end Q473Plus.Lie.Grid.Model
