import CadDegrees
import CadPullback

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition

variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem cad_member_fiber_degree (i : Member g d)
    {L : Type} [Field L] [NumberField L]
    (E : IntermediateField L (AlgebraicClosure L)) [FiniteDimensional L E]
    (base : i.K ≃+* ↥E) :
    Module.finrank ℚ L ≤ d ∧ Module.finrank L E ≤ d := by
  let qbase : i.K ≃ₐ[ℚ] ↥E := { base with
    commutes' := fun z => DFunLike.congr_fun
      (Subsingleton.elim (base.toRingHom.comp (algebraMap ℚ i.K))
        (algebraMap ℚ ↥E)) z }
  apply cad_degree_pair (F := ℚ) (L := L) (E := ↥E) (d := d)
  rw [← qbase.toLinearEquiv.finrank_eq]
  exact i.degree

set_option maxHeartbeats 1200000 in
theorem integralTypes_of_member_fiber_degree (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type} (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (lang : Uniform) (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (real : ∀ j : Fin (d+1), BettiRealization
      (fun x : {x : {x : X // Module.finrank ℚ (k x) ≤ d} //
        Module.finrank ℚ (k x.val) = j.val} => (τ x.val.val).range) t K)
    (fibres : ∀ i : Member g d, ∃ (x : X) (E : IntermediateField (k x) (AlgebraicClosure (k x)))
      (_ : FiniteDimensional (k x) E) (_ : i.K ≃+* ↥E) (b : Ambient),
      ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
        E.fixingSubgroup.map (τ x)) : IntegralTypes g d p := by
  refine integralTypes_of_betti (X := {x : X // Module.finrank ℚ (k x) ≤ d})
    analytic dual (fun x => k x.val) (fun x => τ x.val) (fun x => cont x.val)
    lang t ht K r hr (fun x => Module.finrank ℚ (k x.val)) (fun x => x.property) real ?_
  intro i
  obtain ⟨x,E,fd,base,b,hb⟩ := fibres i
  letI : FiniteDimensional (k x) E := fd
  obtain ⟨closed,relative⟩ := cad_member_fiber_degree i E base
  exact ⟨⟨x,closed⟩,E,fd,relative,b,hb⟩

end Q473Plus
