import Image09
import Surj06

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Cartier473

variable {D X P T : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P) (b : T ⟶ P)
  [IsClosedImmersion d] [IsClosedImmersion i]

theorem image11_power (V : T.affineOpens) (U : (pullback i b).affineOpens)
    (hu : U.1 ≤ (pullback.snd i b) ⁻¹ᵁ V.1) (n : ℕ) :
    ((pullback.snd d (pullback.fst i b)).ker.ideal U) ^ n =
      Ideal.map ((pullback.snd i b).appLE V.1 U.1 hu).hom
        (((pullback.snd d (pullback.fst i b) ≫ pullback.snd i b).ker.ideal V) ^ n) := by
  rw [image09_fibre_chart d i b V U hu, Ideal.map_pow]

end Cartier473
