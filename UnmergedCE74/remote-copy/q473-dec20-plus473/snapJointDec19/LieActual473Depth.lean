import Q473Plus.Lie.LieGrowthCheck

namespace Q473Plus.Lie.Sharp
open Matrix

variable {R : Type} [CommRing R]

def principal (m : ℕ) (p : R) (r : ℕ) : Subgroup (Matrix (Fin m) (Fin m) R)ˣ :=
  congruence (Units.coeHom (Matrix (Fin m) (Fin m) R)) (p ^ r)

theorem principal_depth (m : ℕ) (p : R) (r h : ℕ) (g : principal m p r)
    (hg : g ∈ Subgroup.derivedSeries (principal m p r) h) :
    g.val ∈ principal m p (r * 2 ^ h) :=
  depth ((Units.coeHom (Matrix (Fin m) (Fin m) R)).comp
    (principal m p r).subtype) p r h (fun x => x.property) hg

theorem principal_fixes (m : ℕ) (p : R) (r h : ℕ) (v : Fin m → R)
    (g : principal m p r) (hg : g ∈ Subgroup.derivedSeries (principal m p r) h)
    (j : Fin m) : p ^ (r * 2 ^ h) ∣ (g.val.val *ᵥ v - v) j :=
  fixes ((Units.coeHom (Matrix (Fin m) (Fin m) R)).comp
    (principal m p r).subtype) p r h (fun x => x.property) v g hg j

end Q473Plus.Lie.Sharp
