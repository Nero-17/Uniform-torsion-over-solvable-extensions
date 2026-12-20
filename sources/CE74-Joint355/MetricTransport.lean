import Q473Plus.Effect.LevelConjugation

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem metric_transport {K E D : Type} [Field K] [Ring E] [AddCommGroup D]
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points →+ D) (dual : E → D → D)
    (q : D →+ X.Points) (inverse : ∀ z, p (q z) = z)
    (forward : Set (X.Points →+ D)) (backward : Set (D →+ X.Points))
    (endomorphisms : Set (D →+ D))
    (hp : p ∈ forward) (hq : q ∈ backward)
    (hd : ∀ f, ∃ d ∈ endomorphisms, ∀ z, d z = dual f z)
    (post : ∀ d ∈ endomorphisms, ∀ a ∈ forward, d.comp a ∈ forward)
    (close : ∀ b ∈ backward, ∀ a ∈ forward, b.comp a ∈ geometricEndRing X) :
    ∀ f, ∃ g : E, ∀ x, p ((identify g).val x) = dual f (p x) := by
  intro f
  obtain ⟨d, hd', hval⟩ := hd f
  obtain ⟨g, hg⟩ := identify.surjective
    ⟨q.comp (d.comp p), close q hq _ (post d hd' p hp)⟩
  refine ⟨g, ?_⟩
  intro x
  rw [hg]
  exact (inverse (d (p x))).trans (hval (p x))

#print axioms metric_transport
end Q473Plus.Effect.RankTables
