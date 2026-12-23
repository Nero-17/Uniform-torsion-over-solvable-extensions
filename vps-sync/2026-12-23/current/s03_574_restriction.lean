import s03_574_fixedfield

namespace Q473.FixedField574

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

noncomputable def restrictHom (K : IntermediateField F E) :
    (E ≃ₐ[K] E) →* (E ≃ₐ[F] E) where
  toFun σ := σ.restrictScalars F
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

theorem restrict_iff (K : IntermediateField F E) (σ : E ≃ₐ[F] E) :
    (∃ τ : E ≃ₐ[K] E, restrictHom K τ = σ) ↔ σ ∈ K.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨τ, rfl⟩ x hx
    exact τ.commutes (⟨x, hx⟩ : K)
  · intro h
    let τ : E ≃ₐ[K] E :=
      { σ.toRingEquiv with
        commutes' := fun x => h x.val x.property }
    exact ⟨τ, by ext x; rfl⟩

theorem restriction [IsGalois F E] {ι : Type*} {J : ι → Type*}
    [∀ i, Group (J i)] [∀ i, TopologicalSpace (J i)] [∀ i, IsTopologicalGroup (J i)]
    (f : (E ≃ₐ[F] E) →* (∀ i, J i)) (hf : Continuous f)
    (hs : Function.Surjective f) (p : ι) (U : OpenSubgroup (J p)) :
    let fp : (E ≃ₐ[F] E) →* J p :=
      { toFun := fun σ => f σ p
        map_one' := by simp
        map_mul' := by intros; simp }
    let K := IntermediateField.fixedField (U.toSubgroup.comap fp)
    Set.range (f.comp (restrictHom K)) = {y | y p ∈ U} ∧
      ∀ q : ι, q ≠ p → ∀ u : U, ∀ b : J q, ∃ τ : E ≃ₐ[K] E,
        f (restrictHom K τ) p = u.val ∧ f (restrictHom K τ) q = b ∧
        ∀ i, i ≠ p → i ≠ q → f (restrictHom K τ) i = 1 := by
  classical
  intro fp K
  have hfp : Continuous fp := (continuous_apply p).comp hf
  have he : K.fixingSubgroup = U.toSubgroup.comap fp :=
    (fixedField_comap fp hfp U).2.2.2
  have hr : Set.range (f.comp (restrictHom K)) = {y | y p ∈ U} := by
    ext y
    constructor
    · rintro ⟨τ, rfl⟩
      have ht := (restrict_iff K (restrictHom K τ)).mp ⟨τ, rfl⟩
      rw [he] at ht
      exact ht
    · intro hy
      obtain ⟨σ, rfl⟩ := hs y
      have hm : σ ∈ K.fixingSubgroup := by
        rw [he]
        exact hy
      obtain ⟨τ, ht⟩ := (restrict_iff K σ).mpr hm
      exact ⟨τ, congrArg f ht⟩
  refine ⟨hr, ?_⟩
  intro q hq u b
  let y : ∀ i, J i := Function.update (Function.update (1 : ∀ i, J i) q b) p u.val
  have hp : y p = u.val := by simp [y]
  have hy : y ∈ Set.range (f.comp (restrictHom K)) := by
    rw [hr]
    change y p ∈ U
    rw [hp]
    exact u.property
  obtain ⟨τ, ht⟩ := hy
  change f (restrictHom K τ) = y at ht
  refine ⟨τ, ?_⟩
  rw [ht]
  refine ⟨hp, by simp [y, hq], ?_⟩
  intro i hip hiq
  simp [y, hip, hiq]

#print axioms restriction
end Q473.FixedField574
