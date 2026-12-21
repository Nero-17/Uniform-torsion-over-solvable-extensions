import FrameCover69

namespace Q473Plus.Effect.RankTables
open scoped commutatorElement

theorem frame_degree73 {G K M X : Type*} [Group G] [Group K] [Group M]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    {E F : Type*} [Field E] [Field F] [Algebra ℚ E] [Algebra ℚ F]
    [FiniteDimensional ℚ F] (ι : E →ₐ[ℚ] F) {d : ℕ} (degree : Module.finrank ℚ F ≤ d)
    (res : K →* G) (hr : Continuous res)
    (τ : G →* M) (hc : Continuous τ) (ρ : K →* M)
    (e : M ≃* M) (frame : ∀ b, τ (res b) = e (ρ b))
    (D : ℕ → Subgroup M) (A : ℕ → Subgroup G)
    (d0 : D 0 = ρ.range.map e.toMonoidHom) (a0 : A 0 = res.range)
    (ds : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup M).topologicalClosure)
    (step : ∀ n, A (n+1) = (⁅A n, A n⁆ : Subgroup G).topologicalClosure)
    (S : Set X) (act : M → X → X)
    (stable : ∀ b, Set.MapsTo (act (e (ρ b))) S S) :
    Module.finrank ℚ E ≤ d ∧
    Module.finrank ι.fieldRange F ≤ d ∧
    (res.range.index ≤ Module.finrank ι.fieldRange F → res.range.index ≤ d) ∧
    res.range.map τ = ρ.range.map e.toMonoidHom ∧
    ρ.range.map e.toMonoidHom ≤ τ.range ∧
    IsCompact (↑(ρ.range.map e.toMonoidHom) : Set M) ∧
    ∀ h, D h ≤ ρ.range.map e.toMonoidHom ∧
      (∀ z ∈ D h, ∃ b ∈ A h, b ∈ res.range ∧ τ b = z ∧ Set.MapsTo (act (τ b)) S S) ∧
      (∀ b ∈ (D h).comap τ, Set.MapsTo (act (τ b)) S S) := by
  have base : Module.finrank ℚ E ≤ d :=
    by
      have hi : Function.Injective ι.toLinearMap := ι.injective
      letI : FiniteDimensional ℚ E := FiniteDimensional.of_injective ι.toLinearMap hi
      exact (LinearMap.finrank_le_finrank_of_injective hi).trans degree
  have ext : Module.finrank ι.fieldRange F ≤ d := by
    have hp : 0 < Module.finrank ℚ ι.fieldRange := Module.finrank_pos
    calc
      Module.finrank ι.fieldRange F =
          1 * Module.finrank ι.fieldRange F := (one_mul _).symm
      _ ≤ Module.finrank ℚ ι.fieldRange * Module.finrank ι.fieldRange F :=
        Nat.mul_le_mul_right _ hp
      _ = Module.finrank ℚ F := Module.finrank_mul_finrank ℚ ι.fieldRange F
      _ ≤ d := degree
  exact ⟨base,ext,fun h => h.trans ext,
    frame_cover69 res hr τ hc ρ e frame D A d0 a0 ds step S act stable⟩

#print axioms frame_degree73
end Q473Plus.Effect.RankTables

