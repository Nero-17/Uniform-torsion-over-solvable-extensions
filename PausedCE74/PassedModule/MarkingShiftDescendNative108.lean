import MarkingMomentGalNative104
import MarkingMomentFixNative104
import MarkingDiagonalOrbitNative104
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]


theorem moment_shift_descend108 [Fintype (V ≃ₗ[ZMod 3] W)]
    [TopologicalSpace (W ≃ₗ[ZMod 3] W)] [DiscreteTopology (W ≃ₗ[ZMod 3] W)]
    (b : V ≃ₗ[ZMod 3] W) (σ : Γ →* (W ≃ₗ[ZMod 3] W)) (cont : Continuous σ) :
    ∃ (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
      (z : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V) → K),
      (∀ p i, algebraMap K Ω (z i) = finiteMoments94 a p (a p) i) ∧
      (∀ (g : Γ) (p : V ≃ₗ[ZMod 3] W), a (p.trans (σ g)) = postFree91 g g.injective (a p)) ∧
      (∀ p u, a (markingRight90 p u) = shiftFree91 (a p) u) ∧
      (∀ g p, ∃! u, diagonal104 (p,a p) u = diagonalGal104 σ g (p,a p)) := by
  obtain ⟨a,desc,shift⟩ := marking_free91 b σ cont
  have same (p : V ≃ₗ[ZMod 3] W) : finiteMoments94 a b (a b) = finiteMoments94 a p (a p) := by
    have h : markingRight90 b (markingRelative93 b p) = p := by
      ext x
      exact b.apply_symm_apply (p x)
    exact (finite_orbit94 a shift _ _ _ _).mpr
      ⟨_,h,(shift _ _).symm.trans (congrArg a h)⟩
  have coord (i : momentIndex94 (V ≃ₗ[ZMod 3] W) (V ≃ₗ[ZMod 3] V)) :
      ∃ c : K, algebraMap K Ω c = finiteMoments94 a b (a b) i := by
    have mem : finiteMoments94 a b (a b) i ∈ (⊥ : IntermediateField K Ω) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K Ω)]
      intro g
      change g.val (finiteMoments94 a b (a b) i) = _
      rw [← moment_gal104 σ a desc g.val b (a b) i,← desc]
      exact congrFun (same _).symm i
    exact mem
  choose z hz using coord
  exact ⟨a,z,fun p i => (hz i).trans (congrFun (same p) i),desc,shift,
    moment_transport104 σ a desc shift⟩

#print axioms moment_shift_descend108
end Q473Plus.Lie.Grid.Model
