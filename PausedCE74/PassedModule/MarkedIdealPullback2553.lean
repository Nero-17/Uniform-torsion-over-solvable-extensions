import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Volume.MarkedIdeal
open AlgebraicGeometry.Scheme.IdealSheafData
universe u
variable {X Y E B U W : Scheme.{u}}

/-- The marked closed subscheme retains its full scheme structure. -/
noncomputable def marked (b : B ⟶ X) : X.IdealSheafData := b.ker

theorem marked_recover (b : B ⟶ X) :
    (marked b).subschemeι.ker = marked b := (marked b).ker_subschemeι

theorem pullback_kernel (i : E ⟶ Y) [IsClosedImmersion i]
    (f : X ⟶ Y) (j : W ⟶ X) (k : W ⟶ E)
    (h : IsPullback j k f i) : j.ker = i.ker.comap f := by
  calc
    j.ker = (h.isoPullback.hom ≫ pullback.fst f i).ker := by
      rw [h.isoPullback_hom_fst]
    _ = (pullback.fst f i).ker := Scheme.Hom.ker_comp_of_isIso _ _
    _ = i.ker.comap f := ker_fst_of_isClosedImmersion i f

/-- On a neighbourhood avoiding the other components, the same W represents
both restricted closed subschemes. No reduction is taken. -/
theorem marked_restriction (i : E ⟶ Y) [IsClosedImmersion i]
    (g : X ⟶ Y) (b : B ⟶ X) [IsClosedImmersion b]
    (u : U ⟶ X) [IsOpenImmersion u]
    (j : W ⟶ U) (p : W ⟶ B) (q : W ⟶ E)
    (hb : IsPullback j p u b) (he : IsPullback j q (u ≫ g) i) :
    (marked b).comap u = (i.ker.comap g).comap u := by
  rw [marked, ← pullback_kernel b u j p hb, pullback_kernel i (u ≫ g) j q he,
    comap_comp]

theorem marked_power_restriction (i : E ⟶ Y) [IsClosedImmersion i]
    (g : X ⟶ Y) (b : B ⟶ X) [IsClosedImmersion b]
    (u : U ⟶ X) [IsOpenImmersion u]
    (j : W ⟶ U) (p : W ⟶ B) (q : W ⟶ E)
    (hb : IsPullback j p u b) (he : IsPullback j q (u ≫ g) i)
    (n : ℕ) (V : U.affineOpens) :
    (((marked b).comap u) ^ n).ideal V =
      (((i.ker.comap g).comap u) ^ n).ideal V := by
  rw [marked_restriction i g b u j p q hb he]

end Q473Plus.Volume.MarkedIdeal

