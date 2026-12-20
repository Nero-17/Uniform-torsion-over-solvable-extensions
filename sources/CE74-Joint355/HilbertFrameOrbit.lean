import HilbertBasis

namespace Q473Plus.Effect.Payload
open Matrix Atlas

variable {K L R V : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module L V] {r n : ℕ}

/-- A two-sided matrix witness acts on the ambient coordinates. -/
def hilbertAmbientChange (A B : Matrix (Fin r) (Fin r) L)
    (ab : A * B = 1) (ba : B * A = 1) :
    (Fin r → L) ≃ₗ[L] (Fin r → L) :=
  { A.toLin' with
    invFun := B.toLin'
    left_inv := by
      intro x
      change B.toLin' (A.toLin' x) = x
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, mulVec_mulVec, ba, one_mulVec]
    right_inv := by
      intro x
      change A.toLin' (B.toLin' x) = x
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, mulVec_mulVec, ab, one_mulVec] }

/-- The coordinate test need only describe transport by a specified matrix.
The two frame conditions then use the same presentation and inverse pair. -/
theorem hilbertFrameOrbit (c : R → K) (orbit : Query R (Fin n ⊕ Fin n))
    (embed : (V ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (transport : Matrix (Fin r) (Fin r) L → (Fin n → L) → (Fin n → L) → Prop)
    (test : ∀ x z : Fin n → L, Query.holds c orbit (Sum.elim x z) ↔
      ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧ transport A x z)
    (coordinates : ∀ (a b : V ≃ₗ[L] (Fin r → L)) (A : Matrix (Fin r) (Fin r) L),
      (∀ v, A *ᵥ a v = b v) → ∀ z, transport A (embed a) z ↔ embed b = z) :
    (∀ a b, Query.holds c orbit (Sum.elim (embed a) (embed b))) ∧
    (∀ a z, Query.holds c orbit (Sum.elim (embed a) z) →
      ∃ b : (Fin r → L) ≃ₗ[L] (Fin r → L), embed (a.trans b) = z) := by
  constructor
  · intro a b
    obtain ⟨A, B, ab, ba, h, _⟩ := hilbertFrameMatrices a b
    exact (test _ _).mpr ⟨A, B, ab, ba, (coordinates a b A h _).mpr rfl⟩
  · intro a z hz
    obtain ⟨A, B, ab, ba, h⟩ := (test _ _).mp hz
    let b := hilbertAmbientChange A B ab ba
    refine ⟨b, (coordinates a (a.trans b) A ?_ z).mp h⟩
    intro v
    change A *ᵥ a v = A.toLin' (a v)
    rw [Matrix.toLin'_apply]

end Q473Plus.Effect.Payload
