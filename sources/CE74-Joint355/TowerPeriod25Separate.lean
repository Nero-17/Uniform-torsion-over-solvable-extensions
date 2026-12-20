import TowerPeriod25Frame

namespace Q473Plus.Cad

/-- Separate all geometric points of a finite marking algebra with one
element of the algebra over the original infinite field. -/
theorem markingAlgebraSeparator
    {K A L M : Type*} [Field K] [Infinite K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Finite M]
    (e : M → (A →ₐ[K] L)) (he : Function.Injective e) :
    ∃ a : A, Function.Injective (fun m => e m a) := by
  classical
  letI := Fintype.ofFinite M
  have aux : ∀ s : Finset (M × M), ∃ a : A,
      ∀ p ∈ s, p.1 ≠ p.2 → e p.1 a ≠ e p.2 a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert p s _ ih =>
      obtain ⟨a, ha⟩ := ih
      by_cases hp : p.1 = p.2
      · refine ⟨a, ?_⟩
        intro q hq hne
        rcases Finset.mem_insert.mp hq with rfl | h
        · exact (hne hp).elim
        · exact ha q h hne
      have hb : ∃ b : A, e p.1 b ≠ e p.2 b := by
        by_contra! h
        exact hp (he (AlgHom.ext h))
      obtain ⟨b, hb⟩ := hb
      let bad : M × M → L := fun q =>
        (e q.2 a - e q.1 a) / (e q.1 b - e q.2 b)
      have hf : (algebraMap K L ⁻¹' Set.range bad).Finite :=
        (Set.finite_range bad).preimage (algebraMap K L).injective.injOn
      obtain ⟨c, hc⟩ := hf.exists_notMem
      refine ⟨a + c • b, ?_⟩
      intro q hq hne h
      simp only [map_add, map_smul] at h
      simp only [Algebra.smul_def] at h
      by_cases hq' : e q.1 b = e q.2 b
      · rw [hq'] at h
        rcases Finset.mem_insert.mp hq with rfl | hmem
        · exact hb hq'
        · exact ha q hmem hne (add_right_cancel h)
      · apply hc
        refine ⟨q, ?_⟩
        change (e q.2 a - e q.1 a) / (e q.1 b - e q.2 b) = algebraMap K L c
        symm
        apply (eq_div_iff (sub_ne_zero.mpr hq')).mpr
        rw [mul_sub]
        linear_combination h
  obtain ⟨a, ha⟩ := aux Finset.univ
  refine ⟨a, ?_⟩
  intro m n h
  exact Classical.byContradiction fun hne => ha (m,n) (Finset.mem_univ _) hne h

theorem markingEquivariantSeparator
    {K A L M Γ : Type*} [Field K] [Infinite K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Finite M] [Group Γ]
    [MulAction Γ M] [MulAction Γ L]
    (e : M → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ (σ : Γ) (m : M) (a : A), e (σ • m) a = σ • e m a) :
    ∃ f : M → L, Function.Injective f ∧ ∀ (σ : Γ) (m : M), f (σ • m) = σ • f m := by
  obtain ⟨a, ha⟩ := markingAlgebraSeparator e he
  exact ⟨fun m => e m a, ha, fun σ m => action σ m a⟩

end Q473Plus.Cad
