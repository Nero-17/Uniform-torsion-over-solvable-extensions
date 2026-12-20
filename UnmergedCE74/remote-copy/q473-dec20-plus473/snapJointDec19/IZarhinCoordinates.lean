import ITateAction

namespace Q473Plus.Cad

/-- The coordinate projections of the four products determine the
transported image, even when the target uses a different Galois group. -/
theorem zarhin_coordinate_image473 {R V W U G H : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup U] [Module R U] [Group G] [Group H]
    (ρ : G →* (V ≃ₗ[R] V)) (σ : G →* (W ≃ₗ[R] W)) (τ : H →* (U ≃ₗ[R] U))
    (res : G → H) (surj : Function.Surjective res)
    (coordinates : U ≃ₗ[R] (Fin 4 → V × W))
    (fst : ∀ g u i, (coordinates (τ (res g) u) i).1 = ρ g (coordinates u i).1)
    (snd : ∀ g u i, (coordinates (τ (res g) u) i).2 = σ g (coordinates u i).2) :
    (fun t : (Fin 4 → V × W) ≃ₗ[R] (Fin 4 → V × W) =>
      coordinates.symm.symm.trans (t.trans coordinates.symm)) ''
      Set.range (zarhinRep473 ρ σ) = Set.range τ := by
  have eq (g : G) :
      coordinates.symm.symm.trans ((zarhinRep473 ρ σ g).trans coordinates.symm) =
        τ (res g) := by
    apply LinearEquiv.ext
    intro u
    apply coordinates.injective
    change coordinates (coordinates.symm (zarhinRep473 ρ σ g (coordinates u))) = _
    rw [coordinates.apply_symm_apply]
    funext i
    exact Prod.ext (fst g u i).symm (snd g u i).symm
  ext t
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨res g, (eq g).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := surj h
    exact ⟨_, ⟨g, rfl⟩, eq g⟩

end Q473Plus.Cad
