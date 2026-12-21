import CadClosureJoin
namespace Q473Plus.CadClosure

variable {F k : Type} [Field F] [Field k]
    {E : IntermediateField k (AlgebraicClosure k)}

noncomputable def chosen (base : F ≃+* ↥E) :
    {e : AlgebraicClosure F ≃+* AlgebraicClosure k //
      ∀ z, e (algebraMap F (AlgebraicClosure F) z) = algebraMap E (AlgebraicClosure k) (base z)} := by
  letI : IsAlgClosure E (AlgebraicClosure k) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic k x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top E⟩⟩
  exact ⟨IsAlgClosure.equivOfEquiv (AlgebraicClosure F) (AlgebraicClosure k) base,
    fun z => IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure F) (AlgebraicClosure k) base z⟩

theorem chosen_onto (base : F ≃+* ↥E) :
    Function.Surjective (transport base (chosen base).val (chosen base).property) :=
  transport_surjective base _ _

end Q473Plus.CadClosure

open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_chosen_closures (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (lang : Uniform) (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d)
    (real : ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // deg x = j.val} => (τ x.val).range) t K)
    (fibres : ∀ i : Member g d, ∃ (x : X) (E : IntermediateField (k x) (AlgebraicClosure (k x)))
      (_ : FiniteDimensional (k x) E), Module.finrank ℚ E ≤ d ∧
      ∃ (b : Ambient) (base : i.K ≃+* ↥E), ∀ s,
        ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))) s =
          τ x ((CadClosure.transport base (CadClosure.chosen base).val
            (CadClosure.chosen base).property s).restrictScalars (k x))) : IntegralTypes g d p := by
  apply integralTypes_of_compatible_closures analytic dual k τ cont lang t ht K r hr deg bound real
  intro i
  obtain ⟨x,E,fd,absdeg,b,base,compat⟩ := fibres i
  exact ⟨x,E,fd,absdeg,b,base,(CadClosure.chosen base).val,
    (CadClosure.chosen base).property,compat⟩

end Q473Plus
