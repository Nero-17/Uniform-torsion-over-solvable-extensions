import CadFramedBadIndex

namespace Q473Plus.Cad
open TopologicalSpace
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H] {ι : Type}

set_option maxHeartbeats 1800000 in
theorem FramedSpectrum.dense_zero_index09 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k}
    {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (ch : FramedSpectrum p I cfg pt E τ e t K)
    (cont : ∀ x, Continuous (τ x))
    (Z : Closeds C) (hz : IsIrreducible (Z : Set C))
    (dense : ∀ V : Set C, IsOpen V → ((Z : Set C) ∩ V).Nonempty →
      Dense (pt '' {z | ¬ IsOpen ((τ z).range : Set H) ∧ cfg z ∈ (Z : Set C) ∩ V})) :
    ∃ (U : Set C) (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
      (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G),
      IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧ (∀ x, Continuous (ρ x)) ∧
      (∀ x : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)), ¬ IsOpen ((τ x.val).range : Set H) →
        (ρ x).range.index = 0) ∧
      Dense ((fun x : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) => pt x.val) ''
        {x | (ρ x).range.index = 0}) := by
  obtain ⟨U,G,ρ,op,ne,hρ,step⟩ := ch.bad_index07 Z hz dense
  have zero : ∀ x : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)),
      ¬ IsOpen ((τ x.val).range : Set H) → (ρ x).range.index = 0 := by
    intro x
    apply step x
    rw [MonoidHom.coe_range]
    exact (isCompact_range (cont x.val)).isClosed
  refine ⟨U,G,ρ,op,ne,hρ,zero,?_⟩
  intro y
  refine closure_mono ?_ (dense U op ne y)
  rintro _ ⟨z,hz',rfl⟩
  exact ⟨⟨z,hz'.2⟩,zero ⟨z,hz'.2⟩ hz'.1,rfl⟩

end Q473Plus.Cad
