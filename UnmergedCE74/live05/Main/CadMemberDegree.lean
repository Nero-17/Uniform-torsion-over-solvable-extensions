import CadClosureJoin
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_member_closures (analytic : GeometricUniformisation)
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
      (_ : FiniteDimensional (k x) E),
      ∃ (b : Ambient) (base : i.K ≃+* ↥E)
        (e : AlgebraicClosure i.K ≃+* AlgebraicClosure (k x))
        (he : ∀ z, e (algebraMap i.K (AlgebraicClosure i.K) z) =
          algebraMap (↥E) (AlgebraicClosure (k x)) (base z)), ∀ s,
        ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))) s =
          τ x ((CadClosure.transport base e he s).restrictScalars (k x))) : IntegralTypes g d p := by
  apply integralTypes_of_compatible_closures analytic dual k τ cont lang t ht K r hr deg bound real
  intro i
  obtain ⟨x,E,fd,b,base,e,he,compat⟩ := fibres i
  let qbase : i.K ≃ₐ[ℚ] ↥E := { base with
    commutes' := by
      intro z
      exact DFunLike.congr_fun
        (Subsingleton.elim (base.toRingHom.comp (algebraMap ℚ i.K))
          (algebraMap ℚ ↥E)) z }
  have absdeg : Module.finrank ℚ E ≤ d := by
    rw [← qbase.toLinearEquiv.finrank_eq]
    exact i.degree
  exact ⟨x,E,fd,absdeg,b,base,e,he,compat⟩

end Q473Plus
