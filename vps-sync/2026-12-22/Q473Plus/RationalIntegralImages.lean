import Q473Plus.UniformIntegralImages
import Q473Plus.Cad.ArithmeticModelCharts
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace Matrix
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {g d : ℕ}

variable {p : ℕ} [Fact p.Prime]
local notation "QbarField" => AlgebraicClosure ℚ
local notation "QbaseField" => IntermediateField.adjoin ℚ (∅ : Set QbarField)
local notation "QmodelField" => (⊥ : IntermediateField QbaseField QbarField)

theorem rational_integral_images (analytic : GeometricUniformisation)
    (dual : ∀ i : BoundedVariety g d, (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) →*
      Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → IntermediateField ℚ (AlgebraicClosure ℚ)) [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* (Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]))
    (lang : Uniform) (cont : ∀ x, Continuous (τ x))
    (bound : ∀ x, Module.finrank ℚ (k x) ≤ d)
    (charts : ∀ j : Fin (d+1), ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
      (cfg : {x // Module.finrank ℚ (k x) = j.val} → C),
      Cad.ArithmeticModelCharts p I cfg (fun x =>
        (Cad.configurationRep (k x.val) (residueEnumeration (k x.val) x.property)
          ((τ x.val).comp (residueTransport (k x.val) (residueClosure (k x.val))))).range) (∅ : Set QbarField) QmodelField)
    (lift : ∀ i : BoundedVariety g d, ∃ (x : X) (_ : Algebra (k x) i.K),
      ∀ n : ℕ, 0 < n → ∃ e : (FourPairs (Fin (2*g)) → ZMod (p^n)) ≃+
                              (FourPairs (Fin (2*g)) → ZMod (p^n)),
        ∀ s v, e ((Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n)
          (fourPairRep (allVarietyRep analytic p i.variety i.dimension) (dual i) s)).val *ᵥ v) =
          (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n)
            (τ x (residueRestriction (k x) i.K s))).val *ᵥ e v) :

    ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])), S.Finite ∧
      ∀ (F : Type) [Field F] [NumberField F] (A : AbelianVariety F) (h : A.dim = g),
        Module.finrank ℚ F ≤ d →
        ∃ b : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p],
          (allVarietyRep analytic p A h).range.map (MulAut.conj b).toMonoidHom ∈ S := by

  have ht : AlgebraicIndepOn ℚ id (∅ : Set QbarField) :=
    algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ QbarField).injective
  refine uniform_integral_images analytic dual k τ lang cont ∅ ht QmodelField 1
    (by rw [IntermediateField.rank_bot]; simp) bound ?_ lift
  intro j
  obtain ⟨I,C,dec,fin,top,noeth,cfg,h⟩ := charts j
  exact ⟨I,C,dec,fin,top,noeth,cfg,h.toEtale⟩

end Q473Plus
