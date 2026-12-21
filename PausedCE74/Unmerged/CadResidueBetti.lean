import CadResidue
import Q473Plus.BettiTypes
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_residue_automorphisms (analytic : GeometricUniformisation)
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
      (_ : FiniteDimensional (k x) E), Module.finrank (k x) E ≤ d ∧
      ∃ b : Ambient,
        (↑((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range : Set Ambient) =
        Set.range (fun σ : AlgebraicClosure (k x) ≃ₐ[↥E] AlgebraicClosure (k x) =>
          τ x (σ.restrictScalars (k x)))) : IntegralTypes g d p := by
  apply integralTypes_of_betti analytic dual k τ cont lang t ht K r hr deg bound real
  intro i
  obtain ⟨x,E,fd,rel,b,eq⟩ := fibres i
  refine ⟨x,E,fd,rel,b,?_⟩
  have h := CadResidue.residue_aut_range E (τ x).range (τ x).rangeRestrict
  have he : (τ x).range.subtype.comp (τ x).rangeRestrict = τ x := by
    exact MonoidHom.ext fun _ => rfl
  rw [he] at h
  exact SetLike.coe_injective (eq.trans h)

end Q473Plus
