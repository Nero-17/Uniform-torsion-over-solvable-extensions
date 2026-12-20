import InputLinear

open CategoryTheory AlgebraicGeometry

namespace Cartier473

/-- The common homogeneous tuple lives on the overlap, where the two
chosen coordinates are invertible. No coordinate transition is assumed. -/
theorem normalizedLinear_overlap {P : Scheme.{0}} {K : Type} [Field K] {m : ℕ}
    (c : K →+* Γ(P, ⊤)) (a : Fin m → K)
    (V W B : P.affineOpens) (hv : B.1 ≤ V.1) (hw : B.1 ≤ W.1)
    (x : Fin m → Γ(P, V.1)) (z : Fin m → Γ(P, W.1))
    (q : Fin m → Γ(P, B.1)) (i k : Fin m)
    (u v : (Γ(P, B.1))ˣ) (hu : q i = ↑u) (hv' : q k = ↑v)
    (hx : ∀ j, (P.presheaf.map (homOfLE hv).op).hom (x j) =
      q j * (↑(u⁻¹) : Γ(P, B.1)))
    (hz : ∀ j, (P.presheaf.map (homOfLE hw).op).hom (z j) =
      q j * (↑(v⁻¹) : Γ(P, B.1))) :
    Ideal.span ({(P.presheaf.map (homOfLE hv).op).hom (realLinear c a V x)} :
      Set Γ(P, B.1)) =
    Ideal.span ({(P.presheaf.map (homOfLE hw).op).hom (realLinear c a W z)} :
      Set Γ(P, B.1)) := by
  refine realLinear_overlap c a V W B x z
    (P.presheaf.map (homOfLE hv).op).hom (P.presheaf.map (homOfLE hw).op).hom
    (fun b => inputLinear_coeff V W B hv hw (c b)) i k ?_ ?_
  · rw [hx, hu, Units.mul_inv]
  · intro j
    rw [hx j, hx k, hz j, hv']
    calc
      _ = q j * (↑(u⁻¹) : Γ(P, B.1)) *
          ((v : Γ(P, B.1)) * ↑(v⁻¹)) := by rw [Units.mul_inv, mul_one]
      _ = _ := by ring

end Cartier473
