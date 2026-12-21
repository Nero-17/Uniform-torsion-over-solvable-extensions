import Mathlib
open AlgebraicGeometry CategoryTheory
namespace Cartier473
variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
    (W : Y.affineOpens) (V : X.Opens) (h : V ≤ i ⁻¹ᵁ W.1)

theorem chartKernel113 :
    RingHom.ker (i.appLE W.1 V h).hom = Ideal.comap (i.app W.1).hom
      (RingHom.ker (X.presheaf.map (homOfLE h).op).hom) := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_comap, RingHom.mem_ker]
  rfl

theorem chartKernelPower113 (n : ℕ) :
    Ideal.map (i.app W.1).hom ((RingHom.ker (i.appLE W.1 V h).hom) ^ n) =
      (RingHom.ker (X.presheaf.map (homOfLE h).op).hom) ^ n := by
  rw [Ideal.map_pow, chartKernel113,
    Ideal.map_comap_of_surjective _ (i.app_surjective W.1 W.2)]
end Cartier473
