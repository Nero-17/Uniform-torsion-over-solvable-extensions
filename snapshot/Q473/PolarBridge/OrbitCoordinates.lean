import Q473.PolarBridge.LevelCoordinates

noncomputable section
namespace Q473.PolarBridge

open IntermediateField
variable {F L T : Type} [Field F] [Field L] [Algebra F L] {u N : ℕ}
  [AddCommGroup T] [Module (ZMod (3 ^ u)) T]
  (ρ : (L ≃ₐ[F] L) →* (T ≃ₗ[ZMod (3 ^ u)] T))

/-- All functions on the finite torsion set defined over the ground field. -/
def OrbitCoordinate :=
  {f : T → L // ∀ (σ : L ≃ₐ[F] L) x, σ (f x) = f (ρ σ x)}

private theorem orbit_value (x : T) (z : L)
    (fixed : ∀ σ, ρ σ x = x → σ z = z) :
    ∃ f : OrbitCoordinate ρ, f.val x = z := by
  classical
  have unique (σ τ : L ≃ₐ[F] L) (h : ρ σ x = ρ τ x) : σ z = τ z := by
    have he : ρ (τ⁻¹ * σ) x = x := by
      rw [map_mul, map_inv, LinearEquiv.mul_apply, h]
      exact (ρ τ).symm_apply_apply x
    exact τ.symm_apply_eq.mp (fixed _ he)
  let f (y : T) := if h : ∃ σ, ρ σ x = y then h.choose z else 0
  have value (σ : L ≃ₐ[F] L) : f (ρ σ x) = σ z := by
    have h : ∃ τ, ρ τ x = ρ σ x := ⟨σ, rfl⟩
    unfold f
    rw [dif_pos h]
    exact unique _ _ h.choose_spec
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro σ y
    by_cases h : ∃ τ, ρ τ x = y
    · obtain ⟨τ, rfl⟩ := h
      rw [value, ← LinearEquiv.mul_apply, ← map_mul, value]
      rfl
    · have hn : ¬ ∃ τ, ρ τ x = ρ σ y := by
        rintro ⟨τ, ht⟩
        refine h ⟨σ⁻¹ * τ, ?_⟩
        rw [map_mul, map_inv, LinearEquiv.mul_apply, ht]
        exact (ρ σ).symm_apply_apply y
      simp only [f, dif_neg h, dif_neg hn, map_zero]
  · have he := value 1
    rw [map_one] at he
    exact he

/-- The coordinates of a faithful finite Galois set generate its field:
at a point they take all values in the fixed field of its stabilizer. -/
theorem orbitCoordinates_generate [IsGalois F L] [FiniteDimensional F L]
    (faithful : Function.Injective ρ) :
    IntermediateField.adjoin F
      (Set.range (fun p : T × OrbitCoordinate ρ => p.2.val p.1)) = ⊤ := by
  let E := IntermediateField.adjoin F
      (Set.range (fun p : T × OrbitCoordinate ρ => p.2.val p.1))
  have he : E.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    apply Subgroup.mem_bot.mpr
    apply faithful
    rw [map_one]
    apply LinearEquiv.ext
    intro x
    let H : Subgroup (L ≃ₐ[F] L) := {
      carrier := {τ | ρ τ x = x}
      one_mem' := by rw [Set.mem_setOf, map_one]; rfl
      mul_mem' := by
        intro a b ha hb
        change ρ a x = x at ha
        change ρ b x = x at hb
        change ρ (a * b) x = x
        rw [map_mul, LinearEquiv.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        change ρ a x = x at ha
        change ρ a⁻¹ x = x
        rw [map_inv]
        exact (ρ a).symm_apply_eq.mpr ha.symm }
    have h : σ ∈ (fixedField H).fixingSubgroup := by
      apply (mem_fixingSubgroup_iff _ _).mpr
      intro z hz
      obtain ⟨f, hf⟩ := orbit_value ρ x z ((mem_fixedField_iff H z).mp hz)
      apply (mem_fixingSubgroup_iff _ _).mp hσ
      exact IntermediateField.subset_adjoin _ _ ⟨(x, f), hf⟩
    rw [IntermediateField.fixingSubgroup_fixedField] at h
    exact h
  change E = ⊤
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, he]
  exact top_unique ((le_fixedField_iff_le_fixingSubgroup _ _).mpr bot_le)

def levelCoordinatesOfFaithful [IsGalois F L] [FiniteDimensional F L]
    (faithful : Function.Injective ρ) (b : Module.Basis (Fin N) (ZMod (3 ^ u)) T) :
    LevelCoordinates F L N u where
  T := T
  basis := b
  galois := ρ
  index := OrbitCoordinate ρ
  point := fun x j => j.val x
  equivariant := fun σ x j => j.property σ x
  fieldGenerated := orbitCoordinates_generate ρ faithful

end Q473.PolarBridge
end
