import TateNative44CAD
namespace Q473Plus.Cad.Fiber7

theorem restrictionCover48 {G D C : Type*} [Group G] [Group D] [Group C]
    (ρ : G →* C) (r : D →* G) (d : ℕ) (t : Fin d → G)
    (cover : ∀ g, ∃ i x, g = t i * r x) :
    (ρ.rangeRestrict.comp r).range.FiniteIndex ∧
    (ρ.rangeRestrict.comp r).range.index ≤ d := by
  let H := (ρ.rangeRestrict.comp r).range
  let f : Fin d → ρ.range ⧸ H := fun i => QuotientGroup.mk (ρ.rangeRestrict (t i))
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := Quotient.exists_rep z
    obtain ⟨g, hg⟩ := y.property
    have he : ρ.rangeRestrict g = y := Subtype.ext hg
    obtain ⟨i, x, hx⟩ := cover g
    refine ⟨i, ?_⟩
    apply QuotientGroup.eq.mpr
    rw [← he, hx, map_mul, inv_mul_cancel_left]
    exact ⟨x, rfl⟩
  letI : Finite (ρ.range ⧸ H) := Finite.of_surjective f sur
  have hpos : Nat.card (ρ.range ⧸ H) ≠ 0 := Nat.card_pos.ne'
  exact ⟨⟨hpos⟩, (Nat.card_le_card_of_surjective f sur).trans (by simp)⟩

theorem finiteConjugateRestrictions48 {I C : Type*} [Group C]
    {G D : I → Type*} [∀ i, Group (G i)] [∀ i, Group (D i)]
    (ρ : ∀ i, G i →* C) (r : ∀ i, D i →* G i) (a : I → C) (d : ℕ)
    (cad : (Set.range (fun i => ((MulAut.conj (a i)).toMonoidHom.comp (ρ i)).range)).Finite)
    (small : ∀ U ∈ Set.range (fun i => ((MulAut.conj (a i)).toMonoidHom.comp (ρ i)).range),
      {V : Subgroup U | V.FiniteIndex ∧ V.index ≤ d}.Finite)
    (cover : ∀ i, ∃ t : Fin d → G i, ∀ g, ∃ j x, g = t j * r i x) :
    ∃ S : Set (Subgroup C), S.Finite ∧ ∀ i, ∃ H ∈ S,
      ((ρ i).comp (r i)).range = H.map (MulAut.conj ((a i)⁻¹)).toMonoidHom := by
  let norm := fun i => (MulAut.conj (a i)).toMonoidHom.comp (ρ i)
  have fin := finiteRestrictions44 norm r d cad small (by
    intro i
    obtain ⟨t, ht⟩ := cover i
    exact restrictionCover48 (norm i) (r i) d t ht)
  refine ⟨_, fin, ?_⟩
  intro i
  refine ⟨_, ⟨i, rfl⟩, ?_⟩
  have rev (x : D i) :
      MulAut.conj ((a i)⁻¹) (norm i (r i x)) = ρ i (r i x) := by
    change (a i)⁻¹ * (a i * ρ i (r i x) * (a i)⁻¹) * ((a i)⁻¹)⁻¹ = _
    simp [mul_assoc]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rev x⟩
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (rev x).symm⟩

end Q473Plus.Cad.Fiber7
