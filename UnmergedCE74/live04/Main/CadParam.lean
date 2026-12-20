import Q473Plus.BettiTypes
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]

local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_absolute_specializations (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (S : Set (Subgroup Ambient)) (fin : S.Finite)
    (fibres : ∀ i, ∃ H ∈ S, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank ℚ E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* H,
        Function.Surjective ρ ∧ Continuous ρ ∧ ∃ a : Ambient,
          ((MulAut.conj a).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
          E.fixingSubgroup.map (H.subtype.comp ρ)) :
    IntegralTypes g d p := by

  apply integralTypes_of_specializations analytic dual S fin
  intro i
  obtain ⟨H,hH,K,field,nf,E,fd,deg,ρ,sur,cont,a,eq⟩ := fibres i
  refine ⟨H,hH,K,field,nf,E,fd,?_,ρ,sur,cont,a,eq⟩
  have hk : 0 < Module.finrank ℚ K := Module.finrank_pos
  calc
    Module.finrank K E ≤ Module.finrank ℚ K * Module.finrank K E :=
      Nat.le_mul_of_pos_left _ hk
    _ = Module.finrank ℚ E := Module.finrank_mul_finrank ℚ K E
    _ ≤ d := deg

open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
theorem integralTypes_of_bounded_closed_points (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (lang : Uniform) (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (bound : ∀ x, Module.finrank ℚ (k x) ≤ d)
    (real : ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // Module.finrank ℚ (k x) = j.val} => (τ x.val).range) t K)
    (fibres : ∀ i, ∃ (x : X) (E : IntermediateField (k x) (AlgebraicClosure (k x)))
      (_ : FiniteDimensional (k x) E), Module.finrank ℚ E ≤ d ∧
      ∃ b : Ambient, ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
        E.fixingSubgroup.map (τ x)) : IntegralTypes g d p := by
  apply integralTypes_of_betti analytic dual k τ cont lang t ht K r hr
    (fun x => Module.finrank ℚ (k x)) bound real
  intro i
  obtain ⟨x,E,fd,deg,b,hb⟩ := fibres i
  refine ⟨x,E,fd,?_,b,hb⟩
  rw [← Module.finrank_mul_finrank ℚ (k x) E] at deg
  have hk : 0 < Module.finrank ℚ (k x) := Module.finrank_pos
  exact le_trans (Nat.le_mul_of_pos_left _ hk) deg

end Q473Plus
