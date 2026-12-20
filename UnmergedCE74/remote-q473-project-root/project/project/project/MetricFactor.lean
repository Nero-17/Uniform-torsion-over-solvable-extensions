import Q473Plus.Effect.FineKernel

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.PrimeBridge

theorem geometric_factor_of_descent {K : Type} [Field K] (A : AbelianVariety K)
    (N : ℕ) (onto : ∀ t : A.Points, ∃ x : A.Points, N • x = t)
    (descend : ∀ (y : ↥(geometricEndRing A)) (f : A.Points →+ A.Points),
      (∀ x : A.Points, f (N • x) = y.val x) → f ∈ geometricEndRing A) :
    ∀ y : ↥(geometricEndRing A),
      (∀ x : A.Points, N • x = 0 → y.val x = 0) →
      ∃ z : ↥(geometricEndRing A), ∀ x : A.Points, z.val (N • x) = y.val x := by
  intro y vanish
  have fiber : ∀ a b : A.Points, N • a = N • b → y.val a = y.val b := by
    intro a b h
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact vanish (a - b) (by rw [smul_sub, h, sub_self])
  choose s hs using onto
  have comp : ∀ x : A.Points, y.val (s (N • x)) = y.val x :=
    fun x => fiber _ _ (hs (N • x))
  let f : A.Points →+ A.Points := {
    toFun := fun t => y.val (s t)
    map_zero' := vanish _ (hs 0)
    map_add' := by
      intro a b
      exact (fiber (s (a + b)) (s a + s b)
        (by rw [hs, smul_add, hs, hs])).trans (map_add y.val _ _) }
  exact ⟨⟨f, descend y f comp⟩, comp⟩

end Q473Plus.Effect.RankTables
