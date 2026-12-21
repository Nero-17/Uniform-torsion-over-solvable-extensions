import Linear07

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload

namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}

local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

def linear09_coeff (a : Fin m → Γ(S, ⊤)) (i j : Fin m) :
    Γ(P, π₂ ⁻¹ᵁ coordOpen i) :=
  ((P).presheaf.map (homOfLE (show π₂ ⁻¹ᵁ coordOpen i ≤ ⊤ from le_top)).op).hom
    ((prod.fst : P ⟶ S).appTop (a j))

def linear09_section (a : Fin m → Γ(S, ⊤)) (i : Fin m) :
    Γ(P, π₂ ⁻¹ᵁ coordOpen i) :=
  ∑ j, linear09_coeff a i j * linear07_coord S i j

set_option backward.isDefEq.respectTransparency false in
theorem linear09_ratio (p : ↥(P)) (i j : Fin m) (h : π₂ p ∈ coordOpen i) :
    ((P).presheaf.germ (π₂ ⁻¹ᵁ coordOpen i) p h).hom (linear07_coord S i j) =
    ((π₂).stalkMap p).hom (((projective (Fin m)).presheaf.germ _ _ h).hom
      (coordRatio j i)) := by
  exact ((π₂).germ_stalkMap_apply (coordOpen i) p h (coordRatio j i)).symm

set_option backward.isDefEq.respectTransparency false in
theorem linear09_eval (a : Fin m → Γ(S, ⊤)) (p : ↥(P)) (i : Fin m)
    (h : π₂ p ∈ coordOpen i) :
    ((P).presheaf.germ (π₂ ⁻¹ᵁ coordOpen i) p h).hom (linear09_section a i) =
      linear07_germ a p i h := by
  unfold linear09_section linear07_germ
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, linear09_ratio p i j h]
  exact congrArg (fun t : (P).presheaf.stalk p =>
    t * ((π₂).stalkMap p).hom (((projective (Fin m)).presheaf.germ _ _ h).hom
      (coordRatio j i))) ((P).presheaf.germ_res_apply
        (homOfLE (show π₂ ⁻¹ᵁ coordOpen i ≤ ⊤ from le_top)) p h
        ((prod.fst : P ⟶ S).appTop (a j)))

theorem linear09_overlap (a : Fin m → Γ(S, ⊤)) (p : ↥(P)) (i k : Fin m)
    (hi : π₂ p ∈ coordOpen i) (hk : π₂ p ∈ coordOpen k) :
    ((P).presheaf.germ (π₂ ⁻¹ᵁ coordOpen i) p hi).hom (linear09_section a i) =
      ((P).presheaf.germ (π₂ ⁻¹ᵁ coordOpen k) p hk).hom (linear09_section a k) *
      ((P).presheaf.germ (π₂ ⁻¹ᵁ coordOpen i) p hi).hom (linear07_coord S i k) := by
  rw [linear09_eval a p i hi, linear09_eval a p k hk, linear09_ratio p i k hi]
  exact linear07_transition a p i k hi hk

end
end Cartier473
