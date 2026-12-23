import s04_1240_1_group_identities_local

open CategoryTheory AlgebraicGeometry
universe u
namespace Q473.LocalLaws1240

variable {X Y B C T : Scheme.{u}} {p : X ⟶ B} {q : Y ⟶ C}
  {b : T ⟶ B} {c : T ⟶ C} {D : Ops p} {E : Ops q}

theorem left_inverse_unique1240 (h : Laws E c) (x y : Pt q c)
    (hy : mul E y x = unitPt E c) : y = invPt E x := by
  calc
    y = mul E (unitPt E c) y := (h.left_unit y).symm
    _ = mul E (mul E (invPt E x) x) y :=
      congrArg (fun z => mul E z y) (h.left_inv x).symm
    _ = mul E (invPt E x) (mul E x y) := h.assoc _ _ _
    _ = mul E (invPt E x) (unitPt E c) :=
      congrArg (mul E (invPt E x)) ((h.comm x y).trans hy)
    _ = mul E (unitPt E c) (invPt E x) := h.comm _ _
    _ = invPt E x := h.left_unit _

theorem transition_inverse1240 (hD : Laws D b) (hE : Laws E c)
    (τ : Pt p b → Pt q c)
    (hm : ∀ x y, τ (mul D x y) = mul E (τ x) (τ y))
    (he : τ (unitPt D b) = unitPt E c) (x : Pt p b) :
    τ (invPt D x) = invPt E (τ x) := by
  apply left_inverse_unique1240 hE
  exact (hm (invPt D x) x).symm.trans ((congrArg τ (hD.left_inv x)).trans he)

end Q473.LocalLaws1240
#print axioms Q473.LocalLaws1240.transition_inverse1240
