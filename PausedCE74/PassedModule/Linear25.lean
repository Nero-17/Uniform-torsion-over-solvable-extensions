import Linear09

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
open MvPolynomial

namespace Cartier473
noncomputable section
variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

def linear25_degree_one (a : Fin m → Γ(S, ⊤)) :
    homogeneousSubmodule (Fin m) Γ(S, ⊤) 1 := by
  refine ⟨∑ j, MvPolynomial.C (a j) * MvPolynomial.X j, ?_⟩
  apply Submodule.sum_mem
  intro j _
  have hc : (MvPolynomial.C (a j) : MvPolynomial (Fin m) Γ(S, ⊤)).IsHomogeneous 0 := by
    apply isHomogeneous_C
  have hx : (MvPolynomial.X j : MvPolynomial (Fin m) Γ(S, ⊤)).IsHomogeneous 1 := by
    apply isHomogeneous_X
  exact hc.mul hx

private theorem evaluate_linear58 {R T : Type*} [CommRing R] [CommRing T]
    (c : R →+* T) (x : Fin m → T) (a : Fin m → R) :
    MvPolynomial.eval₂Hom c x (∑ j, MvPolynomial.C (a j) * MvPolynomial.X j) =
      ∑ j, c (a j) * x j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPolynomial.eval₂Hom_C]
  change c (a j) * MvPolynomial.eval₂ c x (MvPolynomial.X j) = c (a j) * x j
  rw [MvPolynomial.eval₂_X]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem linear25_chart (a : Fin m → Γ(S, ⊤)) (i : Fin m) :
    MvPolynomial.eval₂Hom
      (((P).presheaf.map (homOfLE (show π₂ ⁻¹ᵁ coordOpen i ≤ ⊤ from le_top)).op).hom.comp
        (prod.fst : P ⟶ S).appTop.hom)
      (linear07_coord S i) (linear25_degree_one a).val = linear09_section a i := by
  exact evaluate_linear58
    ((((P).presheaf.map (homOfLE (show π₂ ⁻¹ᵁ coordOpen i ≤ ⊤ from le_top)).op).hom).comp
      (prod.fst : P ⟶ S).appTop.hom) (linear07_coord S i) a

end
end Cartier473
