import Q473Plus.Effect.AllCoordinates
import Mathlib

open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload

namespace Cartier473

noncomputable section

variable {I : Type}

def linear06_chart (i : I) : (projective I).affineOpens :=
  ⟨coordOpen i, coord_affine i⟩

theorem linear06_cover (p : projective I) : ∃ i : I, p ∈ (linear06_chart i).1 := by
  have h : p ∈ iSup (coordOpen (I := I)) := by rw [coord_cover]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp h

theorem linear06_nonzero {R : Type} [CommRing R] [Nontrivial R]
    {y : Spec (.of R) ⟶ projective I} {v : I → R} (h : hasCoordinates y v) :
    ∃ i, v i ≠ 0 := by
  by_contra! hn
  have e : Ideal.span (Set.range v) ≤ (⊥ : Ideal R) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_bot.mpr (hn i)
  rw [h.1] at e
  exact top_ne_bot (le_antisymm e bot_le)

variable {m : ℕ}

def linear06_section (a : Fin m → Γ(projective (Fin m), ⊤)) (i : Fin m) :
    Γ(projective (Fin m), coordOpen i) :=
  ∑ j, ((projective (Fin m)).presheaf.map
    (homOfLE (show coordOpen i ≤ ⊤ from le_top)).op).hom (a j) * coordRatio j i

set_option backward.isDefEq.respectTransparency false in
theorem linear06_transition (a : Fin m → Γ(projective (Fin m), ⊤))
    (p : projective (Fin m)) (i k : Fin m) (hi : p ∈ coordOpen i) (hk : p ∈ coordOpen k) :
    ((projective (Fin m)).presheaf.germ _ p hi).hom
      (linear06_section a i) =
    ((projective (Fin m)).presheaf.germ _ p hk).hom
      (linear06_section a k) *
      ((projective (Fin m)).presheaf.germ _ p hi).hom (coordRatio k i) := by
  unfold linear06_section
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have coeff (l : Fin m) (hl : p ∈ coordOpen l) :
      ((projective (Fin m)).presheaf.germ _ p hl).hom
        (((projective (Fin m)).presheaf.map
          (homOfLE (show coordOpen l ≤ ⊤ from le_top)).op).hom (a j)) =
      ((projective (Fin m)).presheaf.germ ⊤ p (by simp)).hom (a j) := by
    exact congrArg (fun f : Γ(projective (Fin m), ⊤) ⟶
      (projective (Fin m)).presheaf.stalk p => f.hom (a j))
      ((projective (Fin m)).presheaf.germ_res
        (homOfLE (show coordOpen l ≤ ⊤ from le_top)) p hl)
  rw [map_mul, map_mul, mul_assoc]
  exact congrArg₂ (· * ·) ((coeff i hi).trans (coeff k hk).symm)
    (ratio_mul p j k i hk hi).symm

end
end Cartier473

