import Q473Plus.ResidueFibre
import Q473Plus.ResidueCharts

namespace Q473Plus

noncomputable def residueEnumeration (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField E] {j : ℕ} (hj : Module.finrank ℚ E = j) :
    (E →ₐ[ℚ] AlgebraicClosure ℚ) ≃ Fin j :=
  Fintype.equivFinOfCardEq ((AlgHom.card ℚ E (AlgebraicClosure ℚ)).trans hj)

end Q473Plus


namespace Q473Plus

noncomputable def residueClosure (E : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    AlgebraicClosure E ≃ₐ[E] AlgebraicClosure ℚ :=
  by
    letI : IsAlgClosure E (AlgebraicClosure ℚ) := by constructor <;> infer_instance
    exact IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure ℚ)

end Q473Plus
namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height
variable {g d : ℕ}

open Q473.PrimeBridge

theorem bettiFamily_of_affine_configurations {p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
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
      Cad.AffineBettiCharts p I cfg (fun x =>
        (Cad.configurationRep (k x.val) (residueEnumeration (k x.val) x.property)
          ((τ x.val).comp (residueTransport (k x.val) (residueClosure (k x.val))))).range) t K)
    (lift : ∀ i : Member g d, ∃ (x : X) (_ : Algebra (k x) i.K)
        (f : i.K →ₐ[k x] AlgebraicClosure (k x))
        (e : AlgebraicClosure i.K ≃+* AlgebraicClosure (k x))
        (b : Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]),
        (∀ a, e (algebraMap i.K _ a) = f a) ∧
        ∀ (s : AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) (u : AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)),
          (∀ z, e (s z) = u (e z)) →
          b * zarhinRep analytic i (dual i) s = τ x u * b) :
    BettiFamily g d p analytic := by
  refine bettiFamily_of_residue analytic dual (fun x => ↥(k x)) τ cont t ht K r hr
    (fun x => Module.finrank ℚ (k x)) bound ?_ lift
  intro j
  obtain ⟨I,C,di,fi,tc,nc,cfg,h⟩ := charts j
  exact betti_of_residue_charts cfg (fun x => k x.val)
    (fun x => residueEnumeration (k x.val) x.property)
    (fun x => residueClosure (k x.val)) (fun x => τ x.val) h
end Q473Plus
