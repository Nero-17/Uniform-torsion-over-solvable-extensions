import CadClosureJoin
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem cad_intertwine_basis {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (b A B : Matrix.GeneralLinearGroup ι R)
    (compat : ∀ j : ι,
      b.val.mulVec (A.val.mulVec (Pi.single j 1)) =
      B.val.mulVec (b.val.mulVec (Pi.single j 1))) :
    MulAut.conj b A = B := by
  have inter : b * A = B * b := by
    apply Units.ext
    change b.val * A.val = B.val * b.val
    ext i j
    have h := compat j
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h i
  rw [MulAut.conj_apply, inter, mul_assoc, mul_inv_cancel, mul_one]

theorem integralTypes_of_zarhin_basis_transport (analytic : GeometricUniformisation)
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
      ∃ (b : Ambient) (base : i.K ≃+* ↥E)
        (e : AlgebraicClosure i.K ≃+* AlgebraicClosure (k x))
        (he : ∀ z, e (algebraMap i.K (AlgebraicClosure i.K) z) =
          algebraMap (↥E) (AlgebraicClosure (k x)) (base z)), ∀ s,
        ∀ j : FourPairs (Fin (2*g)),
          b.val.mulVec (((zarhinRep analytic i (dual i)) s).val.mulVec (Pi.single j 1)) =
            (τ x ((CadClosure.transport base e he s).restrictScalars (k x))).val.mulVec
              (b.val.mulVec (Pi.single j 1))) : IntegralTypes g d p := by
  apply integralTypes_of_compatible_closures analytic dual k τ cont lang t ht K r hr deg bound real
  intro i
  obtain ⟨x,E,fd,absdeg,b,base,e,he,compat⟩ := fibres i
  refine ⟨x,E,fd,absdeg,b,base,e,he,?_⟩
  intro s
  exact cad_intertwine_basis b ((zarhinRep analytic i (dual i)) s)
    (τ x ((CadClosure.transport base e he s).restrictScalars (k x))) (compat s)

end Q473Plus
