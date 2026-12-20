import MetricRestriction

namespace Q473Plus.Effect.RankTables

/-- Restriction of the conjugated isometry to the two intersection lattices. -/
theorem conjugate_intersection_isometry {U : Type} [NormedAddCommGroup U]
    (Λ S : AddSubgroup U) (Tp Tq f G : U ≃+ U)
    (square : ∀ x, G (Tp x) = Tq (f x))
    (integral : f '' (Λ : Set U) = (Λ : Set U))
    (stable : G '' (S : Set U) = (S : Set U))
    (normG : ∀ x, ‖G x‖ = ‖x‖) :
    ∃ e : (Λ.map Tp.toAddMonoidHom ⊓ S : AddSubgroup U) ≃+
        (Λ.map Tq.toAddMonoidHom ⊓ S : AddSubgroup U),
      (∀ x, (e x : U) = G x) ∧ Isometry e := by
  have mem : ∀ x, G x ∈ (Λ.map Tq.toAddMonoidHom ⊓ S : AddSubgroup U) ↔
      x ∈ (Λ.map Tp.toAddMonoidHom ⊓ S : AddSubgroup U) := by
    intro x
    change ((∃ y ∈ Λ, Tq y = G x) ∧ G x ∈ S) ↔
      ((∃ y ∈ Λ, Tp y = x) ∧ x ∈ S)
    constructor
    · rintro ⟨⟨y, hy, eq⟩, hs⟩
      obtain ⟨z, hz, rfl⟩ := (show y ∈ f '' (Λ : Set U) by rw [integral]; exact hy)
      obtain ⟨w, hw, ew⟩ := (show G x ∈ G '' (S : Set U) by rw [stable]; exact hs)
      exact ⟨⟨z, hz, G.injective ((square z).trans eq)⟩, G.injective ew ▸ hw⟩
    · rintro ⟨⟨y, hy, rfl⟩, hs⟩
      refine ⟨⟨f y, ?_, (square y).symm⟩, ?_⟩
      · change f y ∈ (Λ : Set U)
        rw [← integral]
        exact ⟨y, hy, rfl⟩
      · change G (Tp y) ∈ (S : Set U)
        rw [← stable]
        exact ⟨Tp y, hs, rfl⟩
  let e : (Λ.map Tp.toAddMonoidHom ⊓ S : AddSubgroup U) ≃+
      (Λ.map Tq.toAddMonoidHom ⊓ S : AddSubgroup U) :=
    { toFun := fun x => ⟨G x, (mem x).2 x.property⟩
      invFun := fun y => ⟨G.symm y, (mem _).1 (by rw [G.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (G.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (G.apply_symm_apply y)
      map_add' := fun x y => Subtype.ext (map_add G (x : U) (y : U)) }
  refine ⟨e, fun _ => rfl, Isometry.of_dist_eq fun x y => ?_⟩
  change dist (G (x : U)) (G (y : U)) = dist (x : U) (y : U)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, normG]

end Q473Plus.Effect.RankTables
