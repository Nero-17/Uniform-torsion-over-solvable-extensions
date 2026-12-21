import Q473Plus.AllEtaleImages
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace Matrix
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {g d : ℕ}

variable {p : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

structure BoundedVariety (g d : ℕ) where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  variety : AbelianVariety K
  dimension : variety.dim = g
  degree : Module.finrank ℚ K ≤ d

attribute [instance] BoundedVariety.field BoundedVariety.nf

theorem uniform_integral_images (analytic : GeometricUniformisation)
    (dual : ∀ i : BoundedVariety g d, (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) →*
      Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → IntermediateField ℚ (AlgebraicClosure ℚ)) [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* (Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]))
    (lang : Uniform) (cont : ∀ x, Continuous (τ x))
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (bound : ∀ x, Module.finrank ℚ (k x) ≤ d)
    (charts : ∀ j : Fin (d+1), ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
      (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
      (cfg : {x // Module.finrank ℚ (k x) = j.val} → C),
      Cad.EtaleModelCharts p I cfg (fun x =>
        (Cad.configurationRep (k x.val) (residueEnumeration (k x.val) x.property)
          ((τ x.val).comp (residueTransport (k x.val) (residueClosure (k x.val))))).range) t K)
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
  classical
  obtain ⟨n,code,same⟩ := all_etale_images analytic
    (fun i : BoundedVariety g d => i.K) (fun i => i.variety) (fun i => i.dimension)
    (fun i => i.degree) dual k τ lang cont t ht K r hr bound charts lift
  let rep := fun z : Set.range code => Classical.choose z.property
  let image := fun i : BoundedVariety g d => (allVarietyRep analytic p i.variety i.dimension).range
  refine ⟨Set.range (fun z => image (rep z)),Set.finite_range _,?_⟩
  intro F _ _ A h hd
  let i : BoundedVariety g d := ⟨F,A,h,hd⟩
  let z : Set.range code := ⟨code i,i,rfl⟩
  obtain ⟨b,e,hb⟩ := same i (rep z) (Classical.choose_spec z.property).symm
  refine ⟨b,z,?_⟩
  change image (rep z) = (image i).map (MulAut.conj b).toMonoidHom
  have act (x : image i) : MulAut.conj b x.val = (e x).val := by
    change b * x.val * b⁻¹ = _
    rw [hb,mul_inv_cancel_right]
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x.val,x.property,(act x).trans (congrArg Subtype.val hx)⟩
  · rintro ⟨x,hx,rfl⟩
    exact (act ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property

end Q473Plus
