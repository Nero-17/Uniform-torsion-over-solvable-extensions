import Linear11

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload

namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

/-- Evaluation after restriction to any subopen, including a non-affine
one. The same coefficient map works for every chart containing B. -/
theorem linear12_eval (a : Fin m → Γ(S, ⊤)) (i : Fin m)
    (B : (P).Opens) (h : B ≤ π₂ ⁻¹ᵁ coordOpen i)
    {R : Type} [CommRing R] (ev : Γ(P, B) →+* R) :
    ev (((P).presheaf.map (homOfLE h).op).hom (linear09_section a i)) =
      ∑ j, ev (((P).presheaf.map (homOfLE (show B ≤ ⊤ from le_top)).op).hom
        ((prod.fst : P ⟶ S).appTop (a j))) *
        ev (((P).presheaf.map (homOfLE h).op).hom (linear07_coord S i j)) := by
  rw [linear11_restrict a i B h, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_mul ev _ _

set_option backward.isDefEq.respectTransparency false in
theorem linear12_fibre (a : Fin m → Γ(S, ⊤)) (i : Fin m)
    (B : (P).Opens) (h : B ≤ π₂ ⁻¹ᵁ coordOpen i)
    (p : ↥(P)) (hp : p ∈ B) {L : Type} [Field L]
    (e : (P).presheaf.stalk p →+* L) :
    e (((P).presheaf.germ B p hp).hom
      (((P).presheaf.map (homOfLE h).op).hom (linear09_section a i))) =
    ∑ j, e (((P).presheaf.germ ⊤ p (by simp)).hom
        ((prod.fst : P ⟶ S).appTop (a j))) *
      e (((π₂).stalkMap p).hom (((projective (Fin m)).presheaf.germ
        (coordOpen i) (π₂ p) (h hp)).hom (coordRatio j i))) := by
  have res := (P).presheaf.germ_res_apply (homOfLE h) p hp (linear09_section a i)
  refine (congrArg e res).trans ?_
  rw [linear09_eval a p i (h hp)]
  unfold linear07_germ
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_mul e _ _

end
end Cartier473

