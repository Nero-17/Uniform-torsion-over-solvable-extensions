import Q473.PolarBridge.FourAction
import Q473.PolarBridge.TorsionConjugation

/-! Compatibility of Betti reduction and the level action under
passage to two and then four copies. -/

namespace Q473.PolarBridge.Betti

variable {E M T : Type} [Ring E] [AddCommGroup M] [AddCommGroup T] [Module E T]
  (ρ : E →+* Module.End ℤ M) (red : M →+ T)
  (hred : ∀ a x, red (ρ a x) = a • red x)

include hred in
theorem twoAction_red (P : Matrix (Fin 2) (Fin 2) E) (x : M × M) :
    (red.prodMap red) (twoAction ρ P x) =
      ActualTorsion.pairMul P ((red.prodMap red) x) := by
  rw [twoAction_apply]
  change (red (ρ (P 0 0) x.1 + ρ (P 0 1) x.2),
    red (ρ (P 1 0) x.1 + ρ (P 1 1) x.2)) =
    (P 0 0 • red x.1 + P 0 1 • red x.2, P 1 0 • red x.1 + P 1 1 • red x.2)
  simp only [map_add, hred]

include hred in
theorem fourAction_red (P : FourMatrix E) (x : (M × M) × (M × M)) :
    ((red.prodMap red).prodMap (red.prodMap red)) (fourAction ρ P x) =
      torsionOperator P (((red.prodMap red).prodMap (red.prodMap red)) x) := by
  rw [fourAction, twoAction_apply]
  change ((red.prodMap red) (twoAction ρ (P 0 0) x.1 + twoAction ρ (P 0 1) x.2),
    (red.prodMap red) (twoAction ρ (P 1 0) x.1 + twoAction ρ (P 1 1) x.2)) =
    (ActualTorsion.pairMul (P 0 0) ((red.prodMap red) x.1) +
       ActualTorsion.pairMul (P 0 1) ((red.prodMap red) x.2),
     ActualTorsion.pairMul (P 1 0) ((red.prodMap red) x.1) +
       ActualTorsion.pairMul (P 1 1) ((red.prodMap red) x.2))
  simp only [map_add, twoAction_red ρ red hred]

end Q473.PolarBridge.Betti
