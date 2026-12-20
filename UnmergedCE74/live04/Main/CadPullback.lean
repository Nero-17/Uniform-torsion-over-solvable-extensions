import Q473Plus.BettiTypes
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem cad_pullback_image {K Ω Γ Δ : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Group Γ] [Group Δ] (E : IntermediateField K Ω)
    (τ : (Ω ≃ₐ[K] Ω) →* Γ) (ρ : Δ →* Γ)
    (transfer : Δ → (Ω ≃ₐ[E] Ω)) (onto : Function.Surjective transfer)
    (compat : ∀ s, ρ s = τ ((transfer s).restrictScalars K)) :
    ρ.range = E.fixingSubgroup.map τ := by
  ext y
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨(transfer s).restrictScalars K,
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_, (compat s).symm⟩
    intro z hz
    exact (transfer s).commutes (⟨z,hz⟩ : E)
  · rintro ⟨s,hs,rfl⟩
    let t : Ω ≃ₐ[E] Ω := { s.toRingEquiv with
      commutes' := fun z => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hs z.val z.property }
    obtain ⟨a,ha⟩ := onto t
    refine ⟨a,?_⟩
    rw [compat, ha]
    rfl

variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_closed_pullback (analytic : GeometricUniformisation)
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
      ∃ (b : Ambient) (transfer : Gal i.K →
        (AlgebraicClosure (k x) ≃ₐ[E] AlgebraicClosure (k x))),
        Function.Surjective transfer ∧ ∀ s,
        ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))) s =
          τ x ((transfer s).restrictScalars (k x))) : IntegralTypes g d p := by
  apply integralTypes_of_betti analytic dual k τ cont lang t ht K r hr deg bound real
  intro i
  obtain ⟨x,E,fd,absdeg,b,transfer,onto,compat⟩ := fibres i
  letI : FiniteDimensional (k x) E := fd
  have rel : Module.finrank (k x) E ≤ d := by
    rw [← Module.finrank_mul_finrank ℚ (k x) E] at absdeg
    exact (Nat.le_mul_of_pos_left _ (Module.finrank_pos : 0 < Module.finrank ℚ (k x))).trans absdeg
  exact ⟨x,E,fd,rel,b,cad_pullback_image E (τ x) _ transfer onto compat⟩

end Q473Plus
