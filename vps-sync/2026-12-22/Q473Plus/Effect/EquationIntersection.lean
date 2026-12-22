import Q473Plus.Effect.EquationTargetPoint
import Q473Plus.Effect.PairMeetingQuery
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
set_option backward.isDefEq.respectTransparency false
theorem equation_intersection (E : Fin n → List (Formula K (Fin n)))
    (glue : Atlas.Query.holds (algebraMap K Ω) (Atlas.Query.overlapAtlasQuery 1 E) (Empty.elim : Empty → Ω))
    (meet : Atlas.Query.holds (algebraMap K Ω) (Atlas.Query.pairMeetingQuery 1 E) (Empty.elim : Empty → Ω))
    (i j : Fin n)
    (hi : ∃ x : Fin n → Ω, ∀ u, MvPolynomial.eval x (((E i).get u).poly (algebraMap K Ω)) = 0)
    (hj : ∃ x : Fin n → Ω, ∀ u, MvPolynomial.eval x (((E j).get u).poly (algebraMap K Ω)) = 0) :
    Nonempty ((equationCoordinates E ⁻¹ᵁ coordOpen i) ⊓
      (equationCoordinates E ⁻¹ᵁ coordOpen j) : (equationTarget E).Opens) := by
  obtain ⟨x,hx,hj⟩ := (Atlas.Query.pairMeetingQuery_spec (algebraMap K Ω) 1 (map_one _) E).mp meet i j hi hj
  have xi := ((Atlas.Query.overlapAtlasQuery_spec (algebraMap K Ω) 1 (map_one _) E).mp glue i x hx).1
  obtain ⟨y,_,ah⟩ := equation_target_point E i x hx glue
  let p : Spec (CommRingCat.of Ω) := ⟨⊥, inferInstance⟩
  exact ⟨⟨y p,(coordinate_open_iff _ _ ah i).mpr (by rw [xi]; exact one_ne_zero) (show p ∈ ⊤ from trivial),
    (coordinate_open_iff _ _ ah j).mpr hj (show p ∈ ⊤ from trivial)⟩⟩
end Q473Plus.Effect.Payload
