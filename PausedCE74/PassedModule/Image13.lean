import Image09
import Surj06

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Cartier473

theorem image13_power_preimage {D X P T : Scheme.{0}}
    (d : D ⟶ X) (i : X ⟶ P) (b : T ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]
    (V : T.affineOpens) (U : (pullback i b).affineOpens)
    (hu : U.1 = (pullback.snd i b) ⁻¹ᵁ V.1) (n : ℕ) :
    Ideal.comap ((pullback.snd i b).appLE V.1 U.1 hu.le).hom
      (((pullback.snd d (pullback.fst i b)).ker.ideal U) ^ n) =
      ((pullback.snd d (pullback.fst i b) ≫
        pullback.snd i b).ker.ideal V) ^ n ⊔
        (pullback.snd i b).ker.ideal V := by
  rw [image09_fibre_chart d i b V U hu.le, ← Ideal.map_pow]
  have surj : Function.Surjective
      ((pullback.snd i b).appLE V.1 U.1 hu.le).hom := by
    obtain ⟨W, hW⟩ := U
    change W = _ at hu
    subst W
    exact closed_appLE_surjective (pullback.snd i b) V
  have ker : RingHom.ker
      ((pullback.snd i b).appLE V.1 U.1 hu.le).hom =
      (pullback.snd i b).ker.ideal V := by
    obtain ⟨W, hW⟩ := U
    change W = _ at hu
    subst W
    exact closed_appLE_ker (pullback.snd i b) V
  rw [Ideal.comap_map_of_surjective' _ surj, ker]

end Cartier473
