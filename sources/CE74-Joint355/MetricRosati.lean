import Q473Plus.Effect.LevelConjugation

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem rosati_of_weil_levels {K E D : Type} [Field K] [Ring E] [StarRing E]
    [AddCommGroup D] (X : AbelianVariety K)
    (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points →+ D) (ker : ∀ x, p x = 0 → x = 0)
    (dual : E → D → D)
    (transport : ∀ f, ∃ g : E, ∀ x, p ((identify g).val x) = dual f (p x))
    (W : ℕ → Type) (pair : ∀ n, X.Points → D → W n)
    (adj : ∀ n f (x y : ↥(division X.Points (3^n))),
      pair n ((identify f).val x.val) (p y.val) =
        pair n x.val (p ((identify (star f)).val y.val)))
    (functorial : ∀ n f (x y : ↥(division X.Points (3^n))),
      pair n ((identify f).val x.val) (p y.val) = pair n x.val (dual f (p y.val)))
    (right : ∀ (n : ℕ) (a b : X.Points), (3:ℕ)^n • a = 0 → (3:ℕ)^n • b = 0 →
      (∀ x : ↥(division X.Points (3^n)), pair n x.val (p a) = pair n x.val (p b)) → a = b)
    (detect : ∀ f g : E, (∀ (n : ℕ) (y : ↥(division X.Points (3^n))),
      (identify f).val y.val = (identify g).val y.val) → f = g) :
    ∀ f x y, p y = dual f (p x) → (identify (star f)).val x = y := by
  intro f x y hy
  obtain ⟨g, hg⟩ := transport f
  have eq : star f = g := by
    apply detect
    intro n z
    have hz : (3:ℕ)^n • z.val = 0 := z.property
    apply right n
    · rw [← map_nsmul, hz, map_zero]
    · rw [← map_nsmul, hz, map_zero]
    · intro t
      rw [hg, ← adj n f t z, functorial n f t z]
  rw [eq]
  apply sub_eq_zero.mp
  apply ker
  rw [map_sub, hg, hy, sub_self]

end Q473Plus.Effect.RankTables
