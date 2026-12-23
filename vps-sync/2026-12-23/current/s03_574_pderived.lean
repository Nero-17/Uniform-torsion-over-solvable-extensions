import s03_574_restriction
import s03_574_integrallayers

namespace Q473.FixedField574
open IntermediateField Q473.IntegralLayers574
open scoped commutatorElement

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]

theorem continuous_restrictHom (K : IntermediateField F E) :
    Continuous (restrictHom K) := by
  classical
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨L, hL, hsub⟩ := hN
  have hfin : FiniteDimensional K (adjoin K (L : Set E)) := by
    suffices Algebra.EssFiniteType K (adjoin K (L : Set E)) by
      apply Algebra.finite_of_essFiniteType_of_isAlgebraic
    have ht : Algebra.EssFiniteType F L := inferInstance
    rw [essFiniteType_iff] at ht ⊢
    obtain ⟨s, rfl⟩ := ht
    exact ⟨s, (adjoin_adjoin_right (F := K) (K := F) (S := (s : Set E))).symm⟩
  refine (krullTopology_mem_nhds_one_iff K E _).mpr ⟨_, hfin, ?_⟩
  intro σ hσ
  apply hsub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  exact hσ x (subset_adjoin K (L : Set E) hx)

theorem map_D_compact {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    [IsTopologicalGroup H] [CompactSpace G] [T2Space H]
    (g : G →* H) (hg : Continuous g) (A : Subgroup G) (h : ℕ) :
    (D A h).map g = D (A.map g) h := by
  have hc : IsClosedMap g := fun _ hs => (hs.isCompact.image hg).isClosed
  have cl (B : Subgroup G) :
      B.topologicalClosure.map g = (B.map g).topologicalClosure := by
    apply SetLike.coe_injective
    exact (hc.closure_image_eq_of_continuous hg (B : Set G)).symm
  induction h with
  | zero => rfl
  | succ h ih => simp only [D, cl, Subgroup.map_commutator, ih]

theorem pderived {ι : Type*} {J : ι → Type*}
    [∀ i, Group (J i)] [∀ i, TopologicalSpace (J i)] [∀ i, IsTopologicalGroup (J i)]
    [∀ i, T2Space (J i)]
    (f : (E ≃ₐ[F] E) →* (∀ i, J i)) (hf : Continuous f)
    (hs : Function.Surjective f) (p : ι) (U : OpenSubgroup (J p)) :
    let fp : (E ≃ₐ[F] E) →* J p :=
      { toFun := fun σ => f σ p
        map_one' := by simp
        map_mul' := by intros; simp }
    let K := IntermediateField.fixedField (U.toSubgroup.comap fp)
    ∀ h : ℕ, (D (⊤ : Subgroup (E ≃ₐ[K] E)) h).map (fp.comp (restrictHom K)) =
      D U.toSubgroup h := by
  classical
  intro fp K h
  have hp : Continuous fp := (continuous_apply p).comp hf
  have hr : Set.range (f.comp (restrictHom K)) = {y | y p ∈ U} :=
    (restriction f hf hs p U).1
  have h0 : (⊤ : Subgroup (E ≃ₐ[K] E)).map (fp.comp (restrictHom K)) =
      U.toSubgroup := by
    ext x
    constructor
    · rintro ⟨σ, _, rfl⟩
      have hm : f (restrictHom K σ) ∈ Set.range (f.comp (restrictHom K)) := ⟨σ,rfl⟩
      rw [hr] at hm
      exact hm
    · intro hx
      let y := Function.update (1 : ∀ i, J i) p x
      have hy : y p = x := by simp [y]
      have hm : y ∈ Set.range (f.comp (restrictHom K)) := by
        rw [hr]
        change y p ∈ U
        rw [hy]
        exact hx
      obtain ⟨σ, hσ⟩ := hm
      exact ⟨σ, Subgroup.mem_top _, (congrArg (fun t : ∀ i, J i => t p) hσ).trans hy⟩
  rw [map_D_compact (fp.comp (restrictHom K)) (hp.comp (continuous_restrictHom K)), h0]

#print axioms pderived
end Q473.FixedField574
