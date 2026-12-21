import Q473Plus.BaseChange
import Q473Plus.Cad.IntegralConjugacy
import Q473Plus.Cad.ResolvedCoverCharts
namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height
variable {g d : ℕ}

open Q473.PrimeBridge

theorem matrix_family_of_finite_fibres {p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → IntermediateField ℚ (AlgebraicClosure ℚ)) [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* (Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]))
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (bound : ∀ x, Module.finrank ℚ (k x) ≤ d)
    (charts : ∀ j : Fin (d+1), ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
      (cfg : {x // Module.finrank ℚ (k x) = j.val} → C),
      Cad.ResolvedCoverCharts p I cfg (fun x =>
        (Cad.configurationRep (k x.val) (residueEnumeration (k x.val) x.property)
          ((τ x.val).comp (residueTransport (k x.val) (residueClosure (k x.val))))).range) t K)
    (lift : ∀ i : Member g d, ∃ (x : X) (_ : Algebra (k x) i.K),
        ∀ n, 0 < n → ∃ b : Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) (ZMod (p^n)),
        ∀ s, b * Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n) (zarhinRep analytic i (dual i) s) =
          Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n) (τ x (residueRestriction (k x) i.K s)) * b) :
    MatrixCoverFamily g d p analytic := by
  apply matrix_family_of_residue_restriction analytic dual k τ cont t ht K r hr bound
  · intro j
    obtain ⟨I,C,di,fi,tc,nc,cfg,h⟩ := charts j
    exact ⟨I,C,di,fi,tc,nc,cfg,h.toMatrix⟩
  · intro i
    obtain ⟨x,alg,h⟩ := lift i
    exact ⟨x,alg,Cad.integral_conjugacy (zarhinRep analytic i (dual i))
      (fun s => τ x (residueRestriction (k x) i.K s)) h⟩
end Q473Plus
