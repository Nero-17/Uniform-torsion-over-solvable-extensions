import Q473Plus.Effect.ComponentPolynomials
namespace Q473Plus.Effect.RankTables.StandardChart
theorem group_of_translation {A B : Type} [AddCommGroup A] (f : A → B)
    (onto : Function.Surjective f)
    (move : ∀ a b c, f a = f b → f (c+a) = f (c+b)) :
    ∃ (_ : AddCommGroup B) (p : A →+ B), ∀ x, p x = f x := by
  classical
  let H : AddSubgroup A :=
    { carrier := {x | f x = f 0}
      zero_mem' := rfl
      add_mem' := by
        intro x y hx hy
        exact (move y 0 x hy).trans (by rw [add_zero]; exact hx)
      neg_mem' := by
        intro x hx
        exact (show f 0 = f (-x) by simpa using move x 0 (-x) hx).symm }
  let q := QuotientAddGroup.mk' H
  have same (x y : A) : q x = q y ↔ f x = f y := by
    change (x : A ⧸ H) = (y : A ⧸ H) ↔ _
    rw [QuotientAddGroup.eq]
    change f (-x+y) = f 0 ↔ _
    constructor
    · intro h
      simpa using (move _ _ x h).symm
    · intro h
      simpa using (move _ _ (-x) h).symm
  choose g hg using onto
  let e : B ≃ A ⧸ H := Equiv.ofBijective (fun b => q (g b)) (by
    constructor
    · intro x y h
      simpa only [hg] using (same (g x) (g y)).mp h
    · intro y
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H y
      exact ⟨f x, (same _ _).mpr (hg _)⟩)
  have ef : ∀ x, e (f x) = q x := fun x => (same _ _).mpr (hg _)
  letI := e.addCommGroup
  have ha (x y : A) : f (x+y) = f x + f y := by
    apply e.injective
    change e (f (x+y)) = e (e.symm (e (f x) + e (f y)))
    rw [e.apply_symm_apply,ef,ef,ef,map_add]
  have hz : f 0 = 0 := by
    apply e.injective
    change e (f 0) = e (e.symm 0)
    rw [e.apply_symm_apply,ef,map_zero]
  exact ⟨inferInstance, ⟨⟨f,hz⟩,ha⟩, fun _ => rfl⟩
end Q473Plus.Effect.RankTables.StandardChart
