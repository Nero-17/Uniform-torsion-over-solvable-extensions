import HilbertFrameAction
import HilbertFineMap

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    {I : Type} {arity : I → Type} {r n : ℕ}

theorem hilbertForgetCones (H : FineHilbertRepresentation q)
    {V : markedPoints q L → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module L (V y)]
    (cones : ∀ y, ∀ i, Set (arity i → V y))
    (embed : ∀ y, (V y ≃ₗ[L] (Fin r → L)) → Fin n → L)
    {valid : (∀ i, Set (arity i → Fin r → L)) → Prop}
    (code : {s // valid s} ↪ (Fin n → L))
    (rep : ∀ y a, hilbertFrameCode code (embed y a) (hilbertPush (fun v => a v) (cones y)))
    (recover : {s // valid s} → H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (correct : ∀ y (a : V y ≃ₗ[L] (Fin r → L)) (h : valid (hilbertPush (fun v => a v) (cones y))),
      recover ⟨hilbertPush (fun v => a v) (cones y), h⟩ =
        (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K L)))).symm y)
    (y z : markedPoints q L) (a : V y ≃ₗ[L] (Fin r → L)) (b : V z ≃ₗ[L] (Fin r → L))
    (same : embed y a = embed z b) : y = z := by
  obtain ⟨ha, ea⟩ := rep y a
  obtain ⟨hb, eb⟩ := rep z b
  have equalCones := code.injective (ea.trans (same.trans eb.symm))
  apply (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K L)))).symm.injective
  exact (correct y a ha).symm.trans ((congrArg recover equalCones).trans (correct z b hb))

#print axioms hilbertForgetCones
end Q473Plus.Effect.Payload

