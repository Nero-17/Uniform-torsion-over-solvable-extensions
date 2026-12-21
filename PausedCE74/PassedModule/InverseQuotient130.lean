import InversePower130
open AlgebraicGeometry CategoryTheory
namespace Cartier473
variable {X Y D : Scheme.{0}} (f : X ⟶ Y) (d : D ⟶ Y)

noncomputable def inverseQuotient130 {U V : Y.affineOpens} (h : V ≤ U) (n : ℕ) :
    (Γ(X, f ⁻¹ᵁ U.1) ⧸ inversePower130 f d U n) →+*
      (Γ(X, f ⁻¹ᵁ V.1) ⧸ inversePower130 f d V n) :=
  Ideal.Quotient.lift (inversePower130 f d U n)
    ((Ideal.Quotient.mk (inversePower130 f d V n)).comp
      (restrictInverse126 f (show V.1 ≤ U.1 from h)).hom) (by
        intro a ha
        rw [RingHom.comp_apply]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact (Ideal.map_le_iff_le_comap.mp (inversePowerMap130 f d h n).le) ha)

theorem inverseQuotientMk130 {U V : Y.affineOpens} (h : V ≤ U) (n : ℕ)
    (a : Γ(X, f ⁻¹ᵁ U.1)) :
    inverseQuotient130 f d h n (Ideal.Quotient.mk (inversePower130 f d U n) a) =
      Ideal.Quotient.mk (inversePower130 f d V n)
        ((restrictInverse126 f (show V.1 ≤ U.1 from h)).hom a) := rfl

theorem inverseQuotientTrans130 {U V W : Y.affineOpens} (h : V ≤ U) (k : W ≤ V) (n : ℕ) :
    (inverseQuotient130 f d k n).comp (inverseQuotient130 f d h n) =
      inverseQuotient130 f d (k.trans h) n := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.comp_apply, inverseQuotientMk130, inverseQuotientMk130, inverseQuotientMk130]
  exact congrArg (Ideal.Quotient.mk (inversePower130 f d W n))
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (inverseTrans130 f (show V.1 ≤ U.1 from h) (show W.1 ≤ V.1 from k))) a)
end Cartier473
