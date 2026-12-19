import Mathlib

/-! # Open sections of an étale cover and their universal joint epimorphy -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.CountBridge

universe u

variable {A B S Y : Scheme.{u}}

theorem open_immersion_of_etale_section (p : A ⟶ S) [Etale p]
    (j : S ⟶ A) (hj : j ≫ p = 𝟙 S) : IsOpenImmersion j := by
  have : MorphismProperty.HasOfPostcompProperty
      (@IsOpenImmersion : MorphismProperty Scheme.{u}) @Etale := by
    apply MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    intro X Z f hf
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  exact MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Etale)
    j p inferInstance (by rw [hj]; infer_instance)

theorem exists_finite_etale_sections (π : A ⟶ B) (b : S ⟶ B)
    [Etale π] [QuasiCompact π] [CompactSpace S]
    (h : ∀ x : ↥(pullback b π), ∃ j : S ⟶ pullback b π,
      j ≫ pullback.fst b π = 𝟙 S ∧ x ∈ Set.range j) :
    ∃ (ι : Type u) (_ : Finite ι) (s : ι → (S ⟶ A)) (hs : ∀ i, s i ≫ π = b),
      (∀ i, IsOpenImmersion (pullback.lift (f := b) (g := π) (𝟙 S) (s i)
        (by simp [hs]))) ∧
      ∀ x : ↥(pullback b π), ∃ i, x ∈ Set.range
        (pullback.lift (f := b) (g := π) (𝟙 S) (s i) (by simp [hs])) := by
  classical
  have : CompactSpace ↥(pullback b π) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst b π)
  choose j hj hc using h
  have ho (x : ↥(pullback b π)) : IsOpenImmersion (j x) :=
    open_immersion_of_etale_section _ _ (hj x)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun z : ↥(pullback b π) => Set.range (j z))
    (fun z => (j z).isOpenEmbedding.isOpen_range.mem_nhds (hc z))
  let s : ↥t → (S ⟶ A) := fun i => j i.val ≫ pullback.snd b π
  have hs (i : ↥t) : s i ≫ π = b := by
    unfold s
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hj, Category.id_comp]
  have e (i : ↥t) :
      pullback.lift (f := b) (g := π) (𝟙 S) (s i) (by simp [hs]) = j i.val := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hj]
    · exact pullback.lift_snd _ _ _
  refine ⟨↥t, inferInstance, s, hs, ?_, ?_⟩
  · intro i
    rw [e]
    exact ho _
  · intro z
    have hz : z ∈ (⊤ : Set ↥(pullback b π)) := trivial
    rw [← ht, Set.mem_iUnion] at hz
    obtain ⟨w, hw⟩ := hz
    obtain ⟨hwt, hzw⟩ := Set.mem_iUnion.mp hw
    refine ⟨⟨w, hwt⟩, ?_⟩
    rw [e]
    exact hzw

theorem jointly_epi_of_sections (π : A ⟶ B) (b : S ⟶ B)
    {ι : Type u} (s : ι → (S ⟶ A)) (hs : ∀ i, s i ≫ π = b)
    (ho : ∀ i, IsOpenImmersion
      (pullback.lift (f := b) (g := π) (𝟙 S) (s i) (by simp [hs])))
    (hc : ∀ x : ↥(pullback b π), ∃ i, x ∈ Set.range
      (pullback.lift (f := b) (g := π) (𝟙 S) (s i) (by simp [hs])))
    {U : Scheme.{u}} (q : U ⟶ S) (m n : pullback (q ≫ b) π ⟶ Y)
    (h : ∀ i, pullback.lift (f := q ≫ b) (g := π) (𝟙 U) (q ≫ s i) (by simp [hs]) ≫ m =
      pullback.lift (f := q ≫ b) (g := π) (𝟙 U) (q ≫ s i) (by simp [hs]) ≫ n) :
    m = n := by
  let j (i : ι) := pullback.lift (f := b) (g := π) (𝟙 S) (s i) (by simp [hs])
  let k (i : ι) := pullback.lift (f := q ≫ b) (g := π) (𝟙 U) (q ≫ s i) (by simp [hs])
  let 𝒱 : (pullback b π).OpenCover :=
    { I₀ := ι
      X := fun _ => S
      f := j
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨hc, ho⟩ }
  let p := pullback.fst (q ≫ b) π
  let r := pullback.snd (q ≫ b) π
  let v : pullback (q ≫ b) π ⟶ pullback b π :=
    pullback.lift (p ≫ q) r (by rw [Category.assoc]; exact pullback.condition)
  refine Scheme.Cover.hom_ext (𝒱.pullback₁ v) m n fun i => ?_
  let a := pullback.fst v (j i)
  let c := pullback.snd v (j i)
  have e : a ≫ v = c ≫ j i := pullback.condition
  have e₁ : a ≫ p ≫ q = c := by
    have e' := congrArg (fun f => f ≫ pullback.fst b π) e
    simpa only [Category.assoc, v, j, pullback.lift_fst, Category.comp_id] using e'
  have e₂ : a ≫ r = c ≫ s i := by
    have e' := congrArg (fun f => f ≫ pullback.snd b π) e
    simpa only [Category.assoc, v, j, pullback.lift_snd] using e'
  have fac : (a ≫ p) ≫ k i = a := by
    apply pullback.hom_ext
    · change ((a ≫ p) ≫ k i) ≫ p = a ≫ p
      rw [Category.assoc, show k i ≫ p = 𝟙 U from pullback.lift_fst _ _ _,
        Category.comp_id]
    · change ((a ≫ p) ≫ k i) ≫ r = a ≫ r
      rw [Category.assoc, show k i ≫ r = q ≫ s i from pullback.lift_snd _ _ _,
        ← Category.assoc, Category.assoc a p q, e₁, e₂]
  change a ≫ m = a ≫ n
  calc
    a ≫ m = ((a ≫ p) ≫ k i) ≫ m := congrArg (fun f => f ≫ m) fac.symm
    _ = (a ≫ p) ≫ k i ≫ m := Category.assoc _ _ _
    _ = (a ≫ p) ≫ k i ≫ n := congrArg (fun f => (a ≫ p) ≫ f) (h i)
    _ = ((a ≫ p) ≫ k i) ≫ n := (Category.assoc _ _ _).symm
    _ = a ≫ n := congrArg (fun f => f ≫ n) fac

end Q473.CountBridge
