import Q473Plus.Effect.FrameMove
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p : ℕ}

theorem hilbert_orbit_frames (c : R → k) (q : Query R (Fin p))
    (move : ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) → (Fin p → Ω) → Fin p → Ω)
    (stable : ∀ f x, holds c q x → holds c q (move f x))
    (unit : ∀ x, holds c q x → move (LinearEquiv.refl Ω _) x = x)
    (comp : ∀ f g x, holds c q x → move g (move f x) = move (f.trans g) x) :
    ∃ (Y : Set (Fin p → Ω)) (embed : Y → ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) → Fin p → Ω),
      (∀ y f, embed y f = move f y.val) ∧
      (∀ y z f g, embed y f = embed z g → y = z) ∧
      (∀ x, holds c q x ↔ ∃ y f, embed y f = x) ∧
      (∀ y : Y, holds c q y.val) := by
  classical
  let T := {x : Fin p → Ω // holds c q x}
  let E : Setoid T := {
    r := fun x y => ∃ f, move f x.val = y.val
    iseqv := {
      refl := fun x => ⟨_,unit _ x.property⟩
      symm := by
        rintro x y ⟨f,h⟩
        refine ⟨f.symm,?_⟩
        rw [← h,comp _ _ _ x.property, LinearEquiv.self_trans_symm,unit _ x.property]
      trans := by
        rintro x y z ⟨f,h⟩ ⟨g,e⟩
        exact ⟨f.trans g, by rw [← comp _ _ _ x.property,h,e]⟩ } }
  let rep : Quotient E → Fin p → Ω := fun a => a.out.val
  let Y := Set.range rep
  refine ⟨Y,fun y f => move f y.val,fun _ _ => rfl,?_,?_,?_⟩
  · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ f g h
    have e : a = b := by
      rw [← Quotient.out_eq a, ← Quotient.out_eq b]
      apply Quotient.sound
      refine ⟨f.trans g.symm,?_⟩
      change move f a.out.val = move g b.out.val at h
      rw [← comp _ _ _ a.out.property,h,comp _ _ _ b.out.property,
        LinearEquiv.self_trans_symm,unit _ b.out.property]
    exact Subtype.ext (congrArg rep e)
  · intro x
    constructor
    · intro hx
      let t : T := ⟨x,hx⟩
      let a := Quotient.mk E t
      have h : E.r a.out t := Quotient.exact (Quotient.out_eq a)
      exact ⟨⟨rep a,a,rfl⟩,h⟩
    · rintro ⟨⟨_,a,rfl⟩,f,rfl⟩
      exact stable _ _ a.out.property
  · rintro ⟨_,a,rfl⟩
    exact a.out.property
end Q473Plus.Effect.Atlas.Query

