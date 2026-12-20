import HilbertReal24Top

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory AlgebraicGeometry

theorem graph24_open_image_of_lift {K : Type} [Field K] {G P : Scheme.{0}}
    (p : G ⟶ P) (π : P ⟶ Spec (.of K)) [UniversallyClosed p]
    (lift : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
      (y : Spec (.of L) ⟶ P), y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K L)) →
        ∃! x : Spec (.of L) ⟶ G, x ≫ p = y) :
    IsOpenMap p := by
  obtain ⟨inj, surj⟩ := graph24_top p π lift
  have closed : IsClosedMap p := p.isClosedMap
  intro U hU
  have eq : p '' U = (p '' Uᶜ)ᶜ := by
    ext y
    obtain ⟨x, rfl⟩ := surj y
    change p x ∈ p '' U ↔ p x ∉ p '' Uᶜ
    constructor
    · rintro ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
      exact hb (show b ∈ U from (inj (ea.trans eb.symm)) ▸ ha)
    · intro hn
      refine ⟨x, ?_, rfl⟩
      by_contra hx
      exact hn ⟨x, hx, rfl⟩
  rw [eq]
  exact (closed _ hU.isClosed_compl).isOpen_compl

#print axioms graph24_open_image_of_lift
end Q473Plus.Effect.Payload.HilbertGroup
