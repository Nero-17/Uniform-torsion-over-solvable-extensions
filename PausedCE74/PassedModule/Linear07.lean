import Q473Plus.Effect.AllCoordinates
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload

namespace Cartier473

noncomputable section

variable {I : Type} {S : Scheme.{0}}

/-- Coordinates on the relative projective space over S are pulled back
along the second projection. Coefficients come from the first projection. -/
def linear07_coord (S : Scheme.{0}) (i j : I) :
    Γ(S ⨯ projective I, (prod.snd : S ⨯ projective I ⟶ projective I) ⁻¹ᵁ coordOpen i) :=
  (prod.snd : S ⨯ projective I ⟶ projective I).app _ (coordRatio j i)

theorem linear07_cover (p : ↥(S ⨯ projective I)) :
    ∃ i : I, p ∈ (prod.snd : S ⨯ projective I ⟶ projective I) ⁻¹ᵁ coordOpen i := by
  have h : (prod.snd : S ⨯ projective I ⟶ projective I) p ∈
      iSup (coordOpen (I := I)) := by rw [coord_cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨i, hi⟩

variable {m : ℕ}

def linear07_germ (a : Fin m → Γ(S, ⊤)) (p : ↥(S ⨯ projective (Fin m)))
    (i : Fin m) (h : (prod.snd : S ⨯ projective (Fin m) ⟶ projective (Fin m)) p ∈
      coordOpen i) : (S ⨯ projective (Fin m)).presheaf.stalk p :=
  ∑ j, ((S ⨯ projective (Fin m)).presheaf.germ ⊤ p (by simp)).hom
    ((prod.fst : S ⨯ projective (Fin m) ⟶ S).appTop (a j)) *
    ((prod.snd : S ⨯ projective (Fin m) ⟶ projective (Fin m)).stalkMap p).hom
      (((projective (Fin m)).presheaf.germ _ _ h).hom (coordRatio j i))

set_option backward.isDefEq.respectTransparency false in
theorem linear07_transition (a : Fin m → Γ(S, ⊤)) (p : ↥(S ⨯ projective (Fin m)))
    (i k : Fin m)
    (hi : (prod.snd : S ⨯ projective (Fin m) ⟶ projective (Fin m)) p ∈ coordOpen i)
    (hk : (prod.snd : S ⨯ projective (Fin m) ⟶ projective (Fin m)) p ∈ coordOpen k) :
    linear07_germ a p i hi = linear07_germ a p k hk *
      ((prod.snd : S ⨯ projective (Fin m) ⟶ projective (Fin m)).stalkMap p).hom
        (((projective (Fin m)).presheaf.germ _ _ hi).hom (coordRatio k i)) := by
  unfold linear07_germ
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← map_mul]
  exact congrArg (fun t => _ *
    ((prod.snd : S ⨯ projective (Fin m) ⟶ projective (Fin m)).stalkMap p).hom t)
    (ratio_mul _ j k i hk hi).symm

end
end Cartier473
