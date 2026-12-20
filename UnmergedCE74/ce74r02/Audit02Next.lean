import Audit02Join

namespace Q473Plus.Effect.Payload.HilbertReal24ClassOrbit
open CategoryTheory AlgebraicGeometry Atlas

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {D : HilbertReal24Frames u U F R n r orbit} {f : ∀ i, U.X i ⟶ Y}
    {valid : Query R (Fin n)} (C : HilbertReal24ClassOrbit D f valid)

include C in
theorem testIndependent1224 (i j : U.I₀)
    (x : Spec (.of F) ⟶ U.X i) (y : Spec (.of F) ⟶ U.X j)
    (h : x ≫ U.f i = y ≫ U.f j)
    (z : {z : Fin n → F // Query.holds D.c valid z}) :
    Query.holds D.c orbit (Sum.elim (D.read i x) z.val) ↔
    Query.holds D.c orbit (Sum.elim (D.read j y) z.val) := by
  have e := (localOrbit1224_iff C i j x y).mp (localOrbit1224_overlap C i j x y h)
  exact (C.orbit_iff_point1224 ⟨_, C.legal i x⟩ z).trans
    ((show C.point ⟨_, C.legal i x⟩ = C.point z ↔
            C.point ⟨_, C.legal j y⟩ = C.point z by
        rw [C.localClass, C.localClass, e]).trans
      (C.orbit_iff_point1224 ⟨_, C.legal j y⟩ z).symm)

include C in
theorem baseTestOnChart1224 (i : U.I₀) (x : Spec (.of F) ⟶ U.X i)
    (z : {z : Fin n → F // Query.holds D.c valid z}) :
    (∃ j, ∃ y : Spec (.of F) ⟶ U.X j, y ≫ U.f j = x ≫ U.f i ∧
      Query.holds D.c orbit (Sum.elim (D.read j y) z.val)) ↔
    Query.holds D.c orbit (Sum.elim (D.read i x) z.val) := by
  constructor
  · rintro ⟨j, y, h, hy⟩
    exact (testIndependent1224 C j i y x h z).mp hy
  · exact fun hx => ⟨i, x, rfl, hx⟩

end Q473Plus.Effect.Payload.HilbertReal24ClassOrbit
