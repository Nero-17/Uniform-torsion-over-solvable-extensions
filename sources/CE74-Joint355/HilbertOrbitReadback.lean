import HilbertFrameAction

namespace Q473Plus.Effect.Payload
open Atlas

theorem hilbertOrbitReadback {K L R Y : Type} [Field K] [Field L] [Algebra K L]
    {n r : ℕ} (c : R → K) (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n))
    (V : Y → Type) [∀ y, AddCommGroup (V y)] [∀ y, Module L (V y)]
    [∀ y, FiniteDimensional L (V y)] (dim : ∀ y, Module.finrank L (V y) = r)
    (encode : ∀ y, (V y ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (action : ∀ y, HilbertFrameAction c orbit (encode y))
    (point : {x : Fin n → L // Query.holds c valid x} → Y)
    (related : ∀ z, Query.holds c orbit (Sum.elim
      (encode (point z) (LinearEquiv.ofFinrankEq _ _ (by simp [dim]))) z.val)) :
    ∃ basis : ∀ z, V (point z) ≃ₗ[L] (Fin r → L),
      ∀ z, encode (point z) (basis z) = z.val := by
  have recover : ∀ z, ∃ a, encode (point z) a = z.val := by
    intro z
    let a : V (point z) ≃ₗ[L] (Fin r → L) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [dim])
    obtain ⟨b, hb⟩ := (action (point z)).reflect a z.val (related z)
    exact ⟨a.trans b, hb⟩
  exact ⟨fun z => (recover z).choose, fun z => (recover z).choose_spec⟩

end Q473Plus.Effect.Payload
