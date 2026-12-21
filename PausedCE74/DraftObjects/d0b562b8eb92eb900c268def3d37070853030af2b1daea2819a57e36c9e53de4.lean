import ExactJoinFirst19Complete
import Q473Plus.ActualLaws

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact UniformBombieriLang.UniformPoints.PointBounds

/-- For the uniform theorem's inputs the same support works for every member,
including the common recurrence and the maximal prosolvable dimension. -/
theorem uniform_support_and_actual_first {g d : ℕ} (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (faltings : TateSemisimplicity) (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ ∀ i : Member g d,
      (∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion i.variety, p • x = 0 → x = 0) ∧
      CommonLaw analytic i ∧
      ∀ p : ℕ, ∀ [Fact p.Prime],
        let H := actualImage analytic p i
        IsGreatest {W | stableUnder (rationalAction H) ⊤ W ∧ prosolvableOn H W}
          (coreSpace H) := by
  obtain ⟨a,b⟩ := solvable_torsion_of_jacobian hg hd jacobian serre goel analytic
    semisimple lattices poincare quotients
  obtain ⟨S,hp,hs⟩ := geometric_of_field_prime a
  refine ⟨S,hp,?_⟩
  intro i
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := by
    intro h
    obtain ⟨_,bound⟩ := geometric_of_field_card (b h)
    exact (bound i.K i.variety i.dimension i.degree i.nonCM).1
  have supp : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion i.variety, p • x = 0 → x = 0 := by
    intro p h hm x hx
    exact Subtype.ext (hs i.K i.variety i.dimension i.degree i.nonCM p h hm x.val
      x.property (congrArg Subtype.val hx))
  refine ⟨supp,common_law analytic i faltings refs S hp supp,?_⟩
  intro p inst
  exact (actual_greatest analytic p i).1

end Q473Plus
