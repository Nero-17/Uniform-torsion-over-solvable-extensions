import Q473Plus.Effect.Framed
namespace Q473Plus.Effect.Atlas

theorem choose_marked_frames {k K T Y U : Type} [Field K] [Field k] [Algebra K k]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    {V : Y → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module k (V y)]
    [∀ y, FiniteDimensional k (V y)] {p : ℕ}
    (rank : ∀ y, Module.finrank k (V y) = Module.finrank k U)
    (embed : ∀ y, (V y ≃ₗ[k] U) → Fin p → k)
    (orbit : (Fin p → k) → (Fin p → k) → Prop)
    (change : ∀ y f (g : U ≃ₗ[k] U), orbit (embed y f) (embed y (f.trans g)))
    (reflect : ∀ y f q, orbit (embed y f) q → ∃ g : U ≃ₗ[k] U, embed y (f.trans g) = q)
    (forget : ∀ y z f g, embed y f = embed z g → y = z)
    (classify : T → Y) (fixed : T → (k ≃ₐ[K] k) → Prop)
    (conj : ∀ t σ, fixed t σ → ∀ f, ∃ g, σ ∘ embed (classify t) f = embed (classify t) g) :
    ∃ present : T → Fin p → k,
      (∀ t, ∃ y f, embed y f = present t) ∧
      (∀ t σ, fixed t σ → orbit (σ ∘ present t) (present t)) ∧
      ∀ t s, orbit (present t) (present s) ↔ classify t = classify s := by
  let frame (y : Y) := LinearEquiv.ofFinrankEq (V y) U (rank y)
  let rules := frame_checks embed id Function.injective_id
    (fun y => ⟨frame y⟩) orbit change reflect forget
  let present := fun t => embed (classify t) (frame (classify t))
  have realizes (t : T) : framed embed id (present t) (classify t) :=
    ⟨classify t,frame _,rfl,rfl⟩
  refine ⟨present,fun t => ⟨classify t,frame _,rfl⟩,?_,fun t s =>
    (rules.separates _ _ _ _ (realizes t) (realizes s)).symm⟩
  intro t σ h
  obtain ⟨g,hg⟩ := conj t σ h (frame _)
  exact rules.fiber _ _ _ ⟨classify t,g,hg.symm,rfl⟩ (realizes t)
end Q473Plus.Effect.Atlas
