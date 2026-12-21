import SectionKernel53
import JoinStandard26

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {S X D : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem restrict_closed_chart90 (j : Fin m)
    (d : D ⟶ X) (i : X ⟶ P) [IsClosedImmersion d] [IsClosedImmersion i]
    (ha : IsAffineOpen (π₂ ⁻¹ᵁ coordOpen j))
    (hs : Function.Surjective (ambientEval26 (S := S) j)) :
    let U : (P).affineOpens := ⟨π₂ ⁻¹ᵁ coordOpen j, ha⟩
    let q := ambientEval26 (S := S) j
    let e := ((d ≫ i).app U.1).hom.comp q
    Function.Surjective e ∧
    (∀ p, e p = (d.app (i ⁻¹ᵁ U.1)).hom ((i.app U.1).hom (q p))) ∧
    Ideal.map q (RingHom.ker e) = (d ≫ i).ker.ideal U ∧
    Ideal.map ((i.app U.1).hom.comp q) (RingHom.ker e) =
      RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom := by
  intro U q e
  have he : Function.Surjective e :=
    by
      intro z
      obtain ⟨y, rfl⟩ := (d ≫ i).app_surjective U.1 U.2 z
      obtain ⟨p, hp⟩ := hs y
      exact ⟨p, congrArg (fun b => ((d ≫ i).app U.1).hom b) hp⟩
  have h := section_kernel53 d i U q hs
    (RingHom.ker ((i.app U.1).hom.comp q)) (RingHom.ker e) rfl rfl
  refine ⟨he, ?_, h.2.1, ?_⟩
  · intro p
    dsimp only [e, RingHom.comp_apply]
    rw [Scheme.Hom.comp_app]
    rfl
  · rw [← Ideal.map_map]
    exact h.2.2.1

end Cartier473
