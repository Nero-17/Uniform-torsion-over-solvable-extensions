import Q473Plus.ResolvedCoverFamily
import Q473Plus.Cad.EtaleModelCharts
open UniformBombieriLang.UniformPoints.PointBounds
namespace Q473Plus
open Cad TopologicalSpace Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge
open Q473.Variety Q473.DepthBridge Q473.Division Q473.CountBridge Q473.Height

variable {g d p : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

inductive EtaleModelFamily (g d p : ℕ) [Fact p.Prime]
    (analytic : GeometricUniformisation) : Prop where
  | family
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {F Ω X : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (E : X → IntermediateField F Ω) [∀ x, NumberField (E x)]
    (u : ∀ x, AlgebraicClosure (E x) ≃ₐ[E x] Ω)
    (τ : ∀ x, (AlgebraicClosure (E x) ≃ₐ[E x] AlgebraicClosure (E x)) →*
      Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p])
    (cont : ∀ x, Continuous (τ x))
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    [IsGalois K k] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d)
    (charts : ∀ j : Fin (d+1),
      ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
        (_ : TopologicalSpace C) (_ : NoetherianSpace C)
        (cfg : {x // deg x = j.val} → C)
        (e : ∀ x : {x // deg x = j.val}, (E x.val →ₐ[F] Ω) ≃ Fin j.val),
      EtaleModelCharts p I cfg
        (fun x => (configurationRep (E x.val) (e x)
          ((τ x.val).comp (residueTransport (E x.val) (u x.val)))).range) t K)
    (columns : ∀ i : Member g d, ∃ (x : X) (_ : Algebra (E x) i.K)
        (A B : Fin 4 → Matrix (FourPairs (Fin (2*g))) (Fin (2*g)) ℤ_[p]),
        IsUnit (fourPairColumns A B) ∧
        (∀ (s : Gal i.K) j, A j * (tateRep analytic p i s).val =
          (τ x (residueRestriction (E x) i.K s)).val * A j) ∧
        (∀ (s : Gal i.K) j, B j * (dual i s).val =
          (τ x (residueRestriction (E x) i.K s)).val * B j)) :
    EtaleModelFamily g d p analytic


theorem EtaleModelFamily.toResolved {analytic : GeometricUniformisation}
    (h : EtaleModelFamily g d p analytic) : ResolvedCoverFamily g d p analytic := by
  cases h with
  | family dual E u τ cont t ht K r hr deg bound charts columns =>
    refine .family dual E u τ cont t ht K r hr deg bound ?_ columns
    intro j
    obtain ⟨I,C,di,fi,tc,nc,cfg,e,c⟩ := charts j
    exact ⟨I,C,di,fi,tc,nc,cfg,e,c.toPeriod.toAffine.toResolved⟩

theorem EtaleModelFamily.integral {analytic : GeometricUniformisation}
    (h : EtaleModelFamily g d p analytic) (lang : Uniform) :
    IntegralTypes g d p := h.toResolved.integral lang
theorem rigidity_of_etale_models (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (lang : Uniform)
    (charts : ∀ q : ℕ, ∀ [hq : Fact q.Prime], EtaleModelFamily g d q analytic) :
    FilteredFiniteness g d :=
  rigidity_from_original_and_images hg hd jacobian serre goel analytic semisimple
    lattices poincare quotients (fun q _ => (charts q).integral lang)

end Q473Plus






