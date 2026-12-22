import AtlasHitAffine

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

theorem sourceRange {k C S F ι : Type} [Field k] [CommRing C] [CommRing S]
    [Field F] [Algebra k C] [Algebra k S] [Algebra k F] (x : ι → C)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) (σ : C →ₐ[k] F)
    (inj : Function.Injective σ) (j : S →ₐ[k] F) (hj : Function.Injective j)
    (hr : ∀ i, ∃ a, j a = σ (x i)) :
    ∃ t : C →ₐ[k] S, Function.Injective t ∧ j.comp t = σ := by
  have h : Algebra.adjoin k (Set.range x) ≤ j.range.comap σ := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact hr i
  rw [hx] at h
  have lift : ∀ c : C, ∃ a, j a = σ c := fun c => h (show c ∈ (⊤ : Subalgebra k C) from trivial)
  choose t ht using lift
  let u : C →ₐ[k] S :=
    { toFun := t
      map_zero' := hj (by rw [ht, map_zero, map_zero])
      map_one' := hj (by rw [ht, map_one, map_one])
      map_add' := fun a b => hj (by rw [ht, map_add, map_add, ht, ht])
      map_mul' := fun a b => hj (by rw [ht, map_mul, map_mul, ht, ht])
      commutes' := fun r => hj (by rw [ht, σ.commutes, j.commutes]) }
  refine ⟨u, ?_, AlgHom.ext ht⟩
  intro a b hab
  apply inj
  rw [← ht, ← ht]
  exact congrArg j hab

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
