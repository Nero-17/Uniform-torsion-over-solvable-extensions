import HilbertFrameTransport

namespace Q473Plus.Effect.Payload
open Matrix Atlas

variable {K L R V : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module L V] {r n : ℕ}

/-- The range of the encoding may be a proper subset of affine space. -/
def hilbertFrameCode {T : Type} {valid : T → Prop}
    (encode : {s // valid s} ↪ (Fin n → L)) (x : Fin n → L) (s : T) : Prop :=
  ∃ h : valid s, encode ⟨s, h⟩ = x

structure HilbertFrameAction (c : R → K) (orbit : Query R (Fin n ⊕ Fin n))
    (embed : (V ≃ₗ[L] (Fin r → L)) → Fin n → L) where
  I : Type
  arity : I → Type
  cones : ∀ i, Set (arity i → V)
  valid : (∀ i, Set (arity i → Fin r → L)) → Prop
  encode : {s // valid s} ↪ (Fin n → L)
  rep : ∀ a, hilbertFrameCode encode (embed a) (hilbertPush (fun v => a v) cones)
  test : ∀ x z : Fin n → L, Query.holds c orbit (Sum.elim x z) ↔
    ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
      hilbertConeTransport (hilbertFrameCode encode) A x z

namespace HilbertFrameAction

variable {c : R → K} {orbit : Query R (Fin n ⊕ Fin n)}
    {embed : (V ≃ₗ[L] (Fin r → L)) → Fin n → L}

theorem action (h : HilbertFrameAction c orbit embed) :
    (∀ a b, Query.holds c orbit (Sum.elim (embed a) (embed b))) ∧
    (∀ a z, Query.holds c orbit (Sum.elim (embed a) z) →
      ∃ b : (Fin r → L) ≃ₗ[L] (Fin r → L), embed (a.trans b) = z) := by
  refine hilbertConeFrameOrbit c orbit h.cones embed (hilbertFrameCode h.encode)
    ?_ ?_ h.rep h.test
  · rintro x s t ⟨hs, hx⟩ ⟨ht, hy⟩
    exact congrArg Subtype.val (h.encode.injective (hx.trans hy.symm))
  · rintro x y s ⟨hs, hx⟩ ⟨ht, hy⟩
    exact hx.symm.trans hy

theorem change (h : HilbertFrameAction c orbit embed)
    (a : V ≃ₗ[L] (Fin r → L)) (b : (Fin r → L) ≃ₗ[L] (Fin r → L)) :
    Query.holds c orbit (Sum.elim (embed a) (embed (a.trans b))) :=
  h.action.1 a (a.trans b)

theorem reflect (h : HilbertFrameAction c orbit embed)
    (a : V ≃ₗ[L] (Fin r → L)) (z : Fin n → L)
    (hz : Query.holds c orbit (Sum.elim (embed a) z)) :
    ∃ b : (Fin r → L) ≃ₗ[L] (Fin r → L), embed (a.trans b) = z :=
  h.action.2 a z hz

end HilbertFrameAction
end Q473Plus.Effect.Payload
