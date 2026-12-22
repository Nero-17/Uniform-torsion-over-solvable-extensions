import HilbertGluedIso

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem hilbert_map_properties {X Y S : Scheme.{0}}
    (p : X ⟶ S) (q : Y ⟶ S) [IsSeparated p] [QuasiCompact p]
    [LocallyOfFiniteType p] [IsSeparated q] (g : X ⟶ Y) (mapBase : g ≫ q = p) :
    IsSeparated g ∧ QuasiCompact g ∧ LocallyOfFiniteType g := by
  subst p
  exact ⟨IsSeparated.of_comp g q, QuasiCompact.of_comp g q,
    locallyOfFiniteType_of_comp g q⟩

end Q473Plus.Effect.Payload
