import Q473Plus.Surface.SexticJacobian
import PrescribedOddLayers

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact
open scoped commutatorElement Polynomial

theorem sextic_odd_primary_layers (density : sexticDensity isSexticJacobian) :
    ∃ a, Squarefree (sextic a) ∧ ∃ A : AbelianVariety ℚ, isSexticJacobian (sextic a) A ∧ A.dim = 2 ∧
      ∃ (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
        (polar : ∀ (l : ℕ) [Fact l.Prime],
          (LayerCoordinates.representation (Gal ℚ) (C l)).range ≤ standardFour ℤ_[l]),
      (fourRepresentation A C polar).range.index = 2 ∧
      (adelicFourDual.toMonoidHom.comp (fourRepresentation A C polar)).range.index = 2 ∧
      (∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ Odd p) →
        ∀ U : ∀ p, Subgroup (fourFactor p), (∀ p ∈ s, IsOpen (U p : Set (fourFactor p))) →
        (∀ p ∈ s, ProPrimeTower p (U p)) →
        ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
          (∀ p ∈ s, E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor p).comp
            (adelicFourDual.toMonoidHom.comp (fourRepresentation A C polar))) = U p) ∧
          ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
            ∀ (h l : ℕ) [Fact l.Prime], l ∉ s →
              ∀ n : ℕ, ∀ x : torsionOver B.variety (solvableLayer ↥E h),
                (l ^ n) • x = 0 → x = 0) := by
  obtain ⟨a,ha,A,hA,dim,C,polar,image⟩ := sextic_exists density
  refine ⟨a,ha,A,hA,dim,C,polar,image,(adelic_four_dual_index _).trans image,?_⟩
  intro s odd U op pro
  obtain ⟨E,fin,images,nf,B,away⟩ := prescribed_odd_layers A C polar image s odd U op pro
  refine ⟨E,fin,images,nf,B,?_⟩
  intro h l hl out n
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih =>
    intro x hx
    rw [pow_succ, mul_smul] at hx
    exact away h l out x (ih _ hx)

end Q473Plus.Surface
