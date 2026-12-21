import CommonRatio
open MvPolynomial
namespace Q473Plus.Effect.Payload

theorem hilbertCoordinateRetraction473 {K E : Type} [Field K] [Field E] [Algebra K E]
    {d : ℕ} (z : Fin d → E) (A : Subalgebra K E) (hz : ∀ i, z i ∈ A)
    (r : A →ₐ[K] MvPolynomial (Fin d) K)
    (hr : ∀ i, r ⟨z i, hz i⟩ = X i) :
    AlgebraicIndependent K z := by
  let w : Fin d → A := fun i => ⟨z i, hz i⟩
  have hleft : r.comp (aeval w) = AlgHom.id K (MvPolynomial (Fin d) K) := by
    ext i : 1
    simpa [w] using hr i
  have hmap : A.val.comp (aeval w) =
      (aeval z : MvPolynomial (Fin d) K →ₐ[K] E) := by
    ext i
    simp [w]
  change Function.Injective (aeval z : MvPolynomial (Fin d) K →ₐ[K] E)
  rw [← hmap]
  intro p q hpq
  have hw : aeval w p = aeval w q := Subtype.ext hpq
  have h : (r.comp (aeval w)) p = (r.comp (aeval w)) q := congrArg r hw
  rw [hleft] at h
  exact h
end Q473Plus.Effect.Payload
