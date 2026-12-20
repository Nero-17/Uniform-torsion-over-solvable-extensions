import Audit02Next
import HilbertReal24FibreGlue

namespace Q473Plus.Effect.Payload.HilbertReal24Fibre
open CategoryTheory AlgebraicGeometry Atlas

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {K F R : Type} [Field K] [Field F] {n r : ℕ}
    {orbit : Query R (Fin n ⊕ Fin n)} {D : HilbertReal24Frames u U F R n r orbit}
    {p : X ⟶ Spec (.of K)} {q : Y ⟶ Spec (.of K)} {f : ∀ i, U.X i ⟶ Y}
    {t : Spec (.of F) ⟶ Spec (.of K)} {valid : Query R (Fin n)}
    (C : HilbertReal24Fibre D p q f t valid)

attribute [local instance] HilbertReal24Fibre.add HilbertReal24Fibre.modF

theorem readOrbitTarget1224 (i : U.I₀) (x : Spec (.of F) ⟶ U.X i)
    (hx : (x ≫ U.f i) ≫ p = t)
    (y : {y : Spec (.of F) ⟶ Y // y ≫ q = t})
    (b : C.V y ≃ₗ[F] (Fin r → F)) :
    Query.holds D.c orbit (Sum.elim (D.read i x) (C.embed y b)) ↔
      x ≫ f i = y.val := by
  obtain ⟨a,d,ha,hd⟩ := C.localFrame i x hx
  rw [← hd, ← ha]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (C.act a).reflect d (C.embed y b) h
    obtain ⟨_,e₁⟩ := C.recover a (d.trans w)
    obtain ⟨_,e₂⟩ := C.recover y b
    exact congrArg Subtype.val (e₁.symm.trans ((congrArg C.point (Subtype.ext hw)).trans e₂))
  · intro h
    have e : a = y := Subtype.ext h
    subst y
    exact (C.act a).action.1 d b

theorem uniqueChartTarget1224 (i : U.I₀) (x : Spec (.of F) ⟶ U.X i)
    (hx : (x ≫ U.f i) ≫ p = t) :
    ∃! y : {y : Spec (.of F) ⟶ Y // y ≫ q = t},
      ∃ b, Query.holds D.c orbit (Sum.elim (D.read i x) (C.embed y b)) := by
  obtain ⟨a,d,ha,_⟩ := C.localFrame i x hx
  refine ⟨a, ⟨d, (C.readOrbitTarget1224 i x hx a d).mpr ha.symm⟩, ?_⟩
  rintro y ⟨b,h⟩
  exact Subtype.ext (((C.readOrbitTarget1224 i x hx y b).mp h).symm.trans ha.symm)

theorem baseTestTarget1224 (A : HilbertReal24ClassOrbit D f valid)
    (i : U.I₀) (x : Spec (.of F) ⟶ U.X i)
    (hx : (x ≫ U.f i) ≫ p = t)
    (y : {y : Spec (.of F) ⟶ Y // y ≫ q = t})
    (b : C.V y ≃ₗ[F] (Fin r → F)) :
    (∃ j, ∃ z : Spec (.of F) ⟶ U.X j, z ≫ U.f j = x ≫ U.f i ∧
      Query.holds D.c orbit (Sum.elim (D.read j z) (C.embed y b))) ↔
      x ≫ f i = y.val := by
  obtain ⟨h,_⟩ := C.recover y b
  exact (A.baseTestOnChart1224 i x ⟨_, h⟩).trans (C.readOrbitTarget1224 i x hx y b)

end Q473Plus.Effect.Payload.HilbertReal24Fibre
