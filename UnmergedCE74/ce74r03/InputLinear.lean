import RealLinear

open CategoryTheory AlgebraicGeometry

namespace Cartier473

variable {P : Scheme.{0}}

theorem inputLinear_coeff (V W B : P.affineOpens)
    (hv : B.1 ≤ V.1) (hw : B.1 ≤ W.1) (b : Γ(P, ⊤)) :
    (P.presheaf.map (homOfLE hv).op).hom
        ((P.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom b) =
    (P.presheaf.map (homOfLE hw).op).hom
        ((P.presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op).hom b) := by
  have e :
      P.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op ≫
        P.presheaf.map (homOfLE hv).op =
      P.presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op ≫
        P.presheaf.map (homOfLE hw).op := by
    rw [← P.presheaf.map_comp, ← P.presheaf.map_comp]
    exact congrArg P.presheaf.map (Subsingleton.elim _ _)
  exact congrArg (fun f : Γ(P, ⊤) ⟶ Γ(P, B.1) => f.hom b) e

theorem inputLinear_overlap {K : Type} [Field K] {m : ℕ}
    (c : K →+* Γ(P, ⊤)) (a : Fin m → K)
    (V W B : P.affineOpens) (hv : B.1 ≤ V.1) (hw : B.1 ≤ W.1)
    (x : Fin m → Γ(P, V.1)) (z : Fin m → Γ(P, W.1))
    (i k : Fin m) (hi : x i = 1)
    (h : ∀ j, (P.presheaf.map (homOfLE hv).op).hom (x j) =
      (P.presheaf.map (homOfLE hv).op).hom (x k) *
        (P.presheaf.map (homOfLE hw).op).hom (z j)) :
    Ideal.span ({(P.presheaf.map (homOfLE hv).op).hom (realLinear c a V x)} :
      Set Γ(P, B.1)) =
    Ideal.span ({(P.presheaf.map (homOfLE hw).op).hom (realLinear c a W z)} :
      Set Γ(P, B.1)) := by
  exact realLinear_overlap c a V W B x z
    (P.presheaf.map (homOfLE hv).op).hom (P.presheaf.map (homOfLE hw).op).hom
    (fun b => inputLinear_coeff V W B hv hw (c b)) i k (by rw [hi, map_one]) h

end Cartier473
