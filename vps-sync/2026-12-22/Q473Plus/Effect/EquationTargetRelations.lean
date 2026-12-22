import Q473Plus.Effect.EquationTargetPoint
import Q473Plus.Effect.GeometricMembership
import Q473Plus.Effect.GeometricChartGate
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [DecidableEq K] [Encodable K] {n : ℕ}
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem equation_target_relations (E : Fin n → List (Formula K (Fin n)))
    (glue : Atlas.Query.holds (algebraMap K Ω) (Atlas.Query.overlapAtlasQuery 1 E) (Empty.elim : Empty → Ω))
    (rad : ∀ i ∈ liveIndices E, (chartIdealOver Ω (E i)).IsRadical) :
    allPatchRelations (equationBase E) (equationCoordinates E) (Equiv.refl _) E := by
  intro i
  let U := equationCoordinates E ⁻¹ᵁ coordOpen i
  let := (baseRing (equationBase E) U).toAlgebra
  let z : Fin n → Γ(equationTarget E,U) := fun j => (equationCoordinates E).app _ (coordRatio j i)
  change RingHom.ker (MvPolynomial.aeval (R := K) z).toRingHom = equationIdeal (E i)
  apply le_antisymm _ (equationTarget_le E i)
  by_cases hi : i ∈ liveIndices E
  · intro p hp
    obtain ⟨q,rfl⟩ := formula_surj p
    apply (geometric_membership (E i) (Ω := Ω) (rad i hi) q).mpr
    intro x hx
    obtain ⟨y,hy,ah⟩ := equation_target_point E i x hx glue
    have xi := ((Atlas.Query.overlapAtlasQuery_spec (algebraMap K Ω) 1 (map_one _) E).mp glue i x hx).1
    have hv : ⊤ ≤ y ⁻¹ᵁ U := (coordinate_open_iff _ _ ah i).mpr (by rw [xi]; exact one_ne_zero)
    have val (k : Fin n) : chartScalar y hv (z k) = x k := by
      exact (scalar_app_pull y (equationCoordinates E) _ hv _).trans
        ((coordinate_scalar _ _ ah i k hv).trans (by rw [xi,div_one]))
    have zero : chartExpression z q = 0 := (expression_aeval _ _).symm.trans (RingHom.mem_ker.mp hp)
    have eq := scalar_equation (equationBase E) y hy hv z q
    simp only [val,zero] at eq
    simp only [chartScalar,map_zero] at eq
    exact eq.symm
  · simp only [liveIndices,Finset.mem_filter,Finset.mem_univ,true_and,(nonemptyTest (E i)).property,not_ne_iff] at hi
    rw [hi]
    exact le_top
end Q473Plus.Effect.Payload
