import Mathlib

namespace Q473.CE74.SheetDescent
universe u v w t

variable {G : Type u} {H : Type v} [Group G] [Group H]

theorem descend (q : G →* H) (onto : Function.Surjective q)
    {J : Type w} [Preorder J] (X : J → Type t)
    (action : ∀ j, G →* Equiv.Perm (X j))
    (trivialKernel : ∀ j g, q g = 1 → ∀ x, action j g x = x)
    (transitive : ∀ j (x y : X j), ∃ g, action j g x = y)
    (reduce : ∀ {i j : J}, i ≤ j → X j → X i)
    (compatible : ∀ {i j : J} (h : i ≤ j) g (x : X j),
      reduce h (action j g x) = action i g (reduce h x)) :
    ∃! downstairs : ∀ j, H →* Equiv.Perm (X j),
      (∀ j g, downstairs j (q g) = action j g) ∧
      (∀ j (x y : X j), ∃ a, downstairs j a x = y) ∧
      (∀ {i j : J} (h : i ≤ j) a (x : X j),
        reduce h (downstairs j a x) = downstairs i a (reduce h x)) := by
  have same : ∀ j (g k : G), q g = q k → action j g = action j k := by
    intro j g k e
    have he : action j (g⁻¹ * k) = 1 := by
      apply Equiv.ext
      exact trivialKernel j _ (by rw [map_mul, map_inv, e, inv_mul_cancel])
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact he
  have surj : Function.Surjective q := onto
  unfold Function.Surjective at onto
  choose lift hlift using onto
  let downstairs : ∀ j, H →* Equiv.Perm (X j) := fun j =>
    { toFun := fun a => action j (lift a)
      map_one' := by
        exact (same j (lift 1) 1 (by rw [hlift, map_one])).trans (map_one (action j))
      map_mul' := by
        intro a b
        exact (same j (lift (a * b)) (lift a * lift b)
          (by rw [hlift, map_mul, hlift, hlift])).trans (map_mul (action j) _ _) }
  have factor : ∀ j g, downstairs j (q g) = action j g :=
    fun j g => same j (lift (q g)) g (hlift _)
  refine ⟨downstairs, ⟨factor, ?_, ?_⟩, ?_⟩
  · intro j x y
    obtain ⟨g, hg⟩ := transitive j x y
    exact ⟨q g, by rw [factor, hg]⟩
  · intro i j h a x
    obtain ⟨g, rfl⟩ := surj a
    rw [factor, factor]
    exact compatible h g x
  · intro other ho
    funext j
    apply MonoidHom.ext
    intro a
    obtain ⟨g, rfl⟩ := surj a
    exact (ho.1 j g).trans (factor j g).symm

end Q473.CE74.SheetDescent
