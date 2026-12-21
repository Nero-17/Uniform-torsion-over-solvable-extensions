import JoinStandard26

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Q473Plus.Effect.Payload
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem imageKernelMap94 {X P : Scheme.{0}} (i : X ⟶ P) [QuasiCompact i]
    (U : P.affineOpens) {R : Type} [CommRing R]
    (q : R →+* Γ(P, U.1)) (surj : Function.Surjective q) :
    Ideal.map q (RingHom.ker ((i.app U.1).hom.comp q)) = i.ker.ideal U := by
  rw [Scheme.Hom.ker_apply]
  change Ideal.map q (Ideal.comap q (RingHom.ker (i.app U.1).hom)) = _
  exact Ideal.map_comap_of_surjective q surj _

variable {S X D : Scheme.{0}} [IsAffine S] {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)

set_option backward.isDefEq.respectTransparency false in
theorem imageKernelPair94 (i : X ⟶ P) (d : D ⟶ X) [QuasiCompact i] [QuasiCompact d] (j : Fin m)
    (surj : Function.Surjective (ambientEval26 (S := S) j)) :
    let U := standard_open09 S j
    let q := ambientEval26 (S := S) j
    let J := RingHom.ker ((i.app U.1).hom.comp q)
    let K := RingHom.ker (((d ≫ i).app U.1).hom.comp q)
    Ideal.map q J = i.ker.ideal U ∧
      Ideal.map q K = (d ≫ i).ker.ideal U ∧ J ≤ K := by
  intro U q J K
  refine ⟨imageKernelMap94 i U q surj, imageKernelMap94 (d ≫ i) U q surj, ?_⟩
  intro x hx
  change (i.app U.1).hom (q x) = 0 at hx
  change (d.app (i ⁻¹ᵁ U.1)).hom ((i.app U.1).hom (q x)) = 0
  rw [hx, map_zero]

end Cartier473
