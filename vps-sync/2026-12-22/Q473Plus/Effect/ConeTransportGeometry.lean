import Q473Plus.Effect.TripleTransform

namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω X : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [TopologicalSpace X] {r p l : ℕ} {S : Set X}

theorem cone_transport_geometry (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (eq : coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x))
    (v : X → Fin r → Ω) (irr : IsIrreducible S) (nz : ∀ t ∈ S, v t ≠ 0)
    (span : Submodule.span Ω (v '' S) = ⊤)
    (closed : ∀ L : (Fin r → Ω) →ₗ[Ω] Ω, IsClosed {t | L (v t) = 0})
    (cone : ∀ u : Fin r → Ω, u ≠ 0 ∧
      holds c (coneQuery one a) (Sum.elim x (fun j => u j.2)) ↔ u ∈ v '' S) :
    IsIrreducible S ∧ (∀ t ∈ S, (f ∘ v) t ≠ 0) ∧
    Submodule.span Ω ((f ∘ v) '' S) = ⊤ ∧
    (∀ L : (Fin r → Ω) →ₗ[Ω] Ω, IsClosed {t | L ((f ∘ v) t) = 0}) ∧
    (∀ u : Fin r → Ω, u ≠ 0 ∧
      holds c (coneQuery one a) (Sum.elim y (fun j => u j.2)) ↔ u ∈ (f ∘ v) '' S) := by
  refine ⟨irr, fun t ht => by simpa [Function.comp_apply] using nz t ht, ?_,
    fun L => closed (L.comp f.toLinearMap), ?_⟩
  · have he : (f ∘ v) '' S = f.toLinearMap '' (v '' S) := by
      rw [Set.image_image] <;> rfl
    rw [he, ← Submodule.map_span, span, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr f.surjective
  · intro u
    obtain ⟨w, rfl⟩ := f.surjective u
    rw [cone_transform_points c one a x y f eq w]
    have hn : f w ≠ 0 ↔ w ≠ 0 := by simp
    rw [hn, cone w]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, he⟩
      exact ⟨t, ht, f.injective he⟩

end Q473Plus.Effect.Atlas.Query

