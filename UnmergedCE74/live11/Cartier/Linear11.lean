import Linear09

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload

namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option backward.isDefEq.respectTransparency false in
theorem linear11_coeff (a : Fin m → Γ(S, ⊤)) (i j : Fin m)
    (B : (P).Opens) (h : B ≤ π₂ ⁻¹ᵁ coordOpen i) :
    ((P).presheaf.map (homOfLE h).op).hom (linear09_coeff a i j) =
      ((P).presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom
        ((prod.fst : P ⟶ S).appTop (a j)) := by
  have e :
      (P).presheaf.map (homOfLE (show π₂ ⁻¹ᵁ coordOpen i ≤ ⊤ from le_top)).op ≫
        (P).presheaf.map (homOfLE h).op =
      (P).presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op := by
    rw [← (P).presheaf.map_comp]
    exact congrArg (P).presheaf.map (Subsingleton.elim _ _)
  exact congrArg (fun f : Γ(P, ⊤) ⟶ Γ(P, B) =>
    f.hom ((prod.fst : P ⟶ S).appTop (a j))) e

theorem linear11_restrict (a : Fin m → Γ(S, ⊤)) (i : Fin m)
    (B : (P).Opens) (h : B ≤ π₂ ⁻¹ᵁ coordOpen i) :
    ((P).presheaf.map (homOfLE h).op).hom (linear09_section a i) =
      ∑ j, ((P).presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom
        ((prod.fst : P ⟶ S).appTop (a j)) *
        ((P).presheaf.map (homOfLE h).op).hom (linear07_coord S i j) := by
  unfold linear09_section
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, linear11_coeff a i j B h]

end
end Cartier473
