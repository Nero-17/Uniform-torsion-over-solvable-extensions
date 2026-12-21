import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
open MvPolynomial
theorem coeffSquareNative109 {B X K : Type} [Field K] (u : B → K) (x : X → K) :
    (aeval (Sum.elim u x)).toRingHom.comp
      (rename (Sum.inl : B → B ⊕ X) (R := K)).toRingHom = (aeval u).toRingHom := by
  have e : (aeval (Sum.elim u x)).comp
      (rename (Sum.inl : B → B ⊕ X) (R := K)) = aeval u := by
    ext i
    simp
  exact congrArg (fun f : MvPolynomial B K →ₐ[K] K => f.toRingHom) e

theorem rootOnSourceNative109 {B X K : Type} [Field K] (u : B → K) (x : X → K)
    (P : Polynomial (MvPolynomial B K)) (z : MvPolynomial (B ⊕ X) K)
    (hz : aeval (Sum.elim u x)
      (P.eval₂ (rename (Sum.inl : B → B ⊕ X) (R := K)).toRingHom z) = 0) :
    (P.map (aeval u).toRingHom).IsRoot (aeval (Sum.elim u x) z) := by
  let j := (rename (Sum.inl : B → B ⊕ X) (R := K)).toRingHom
  let f := (aeval u (R := K)).toRingHom
  let r := (aeval (Sum.elim u x) (R := K)).toRingHom
  have e : r.comp (Polynomial.eval₂RingHom j z) = Polynomial.eval₂RingHom f (r z) := by
    ext a
    · simpa [r, f, j] using DFunLike.congr_fun (coeffSquareNative109 u x) a
    · simp
  change (P.map f).eval (r z) = 0
  rw [Polynomial.eval_map]
  change Polynomial.eval₂RingHom f (r z) P = 0
  rw [← e, RingHom.comp_apply]
  exact hz
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
