import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.MvPolynomial.Basic

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry MvPolynomial

variable {I J K : Type} [Field K]

noncomputable def evalPoint (a : I → K) (z : J → K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (MvPolynomial (I ⊕ J) K)) :=
  Spec.map (CommRingCat.ofHom (aeval (Sum.elim a z)).toRingHom)

theorem evalPoint_injective (a : I → K) : Function.Injective (evalPoint (J := J) a) := by
  intro z w h
  have eq := Spec.map_injective h
  funext j
  have hx := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) (X (Sum.inr j))
  change aeval (Sum.elim a z) (X (Sum.inr j)) = aeval (Sum.elim a w) (X (Sum.inr j)) at hx
  simpa using hx

theorem mem_evalPoint_iff (a : I → K) (z : J → K) (P : MvPolynomial (I ⊕ J) K) :
    P ∈ (evalPoint a z (IsLocalRing.closedPoint K)).asIdeal ↔ aeval (Sum.elim a z) P = 0 := by
  change aeval (Sum.elim a z) P ∈ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

end Q473Plus.Effect.Degree

