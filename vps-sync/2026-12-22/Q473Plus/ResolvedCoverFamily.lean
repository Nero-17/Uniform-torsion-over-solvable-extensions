import Q473Plus.MatrixCoverFamily
import Q473Plus.Cad.ResolvedCoverCharts
import Q473Plus.ResidueLift
open UniformBombieriLang.UniformPoints.PointBounds
namespace Q473Plus
open Cad TopologicalSpace Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge
open Q473.Variety Q473.DepthBridge Q473.Division Q473.CountBridge Q473.Height

variable {g d p : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

inductive ResolvedCoverFamily (g d p : ℕ) [Fact p.Prime]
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
      ResolvedCoverCharts p I cfg
        (fun x => (configurationRep (E x.val) (e x)
          ((τ x.val).comp (residueTransport (E x.val) (u x.val)))).range) t K)
    (columns : ∀ i : Member g d, ∃ (x : X) (_ : Algebra (E x) i.K)
        (A B : Fin 4 → Matrix (FourPairs (Fin (2*g))) (Fin (2*g)) ℤ_[p]),
        IsUnit (fourPairColumns A B) ∧
        (∀ (s : Gal i.K) j, A j * (tateRep analytic p i s).val =
          (τ x (residueRestriction (E x) i.K s)).val * A j) ∧
        (∀ (s : Gal i.K) j, B j * (dual i s).val =
          (τ x (residueRestriction (E x) i.K s)).val * B j)) :
    ResolvedCoverFamily g d p analytic

theorem ResolvedCoverFamily.toMatrix {analytic : GeometricUniformisation}
    (h : ResolvedCoverFamily g d p analytic) : MatrixCoverFamily g d p analytic := by
  cases h with
  | family dual E u τ cont t ht K r hr deg bound charts columns =>
    refine .family dual E u τ cont t ht K r hr deg bound ?_ ?_
    · intro j
      obtain ⟨I,C,di,fi,tc,nc,cfg,e,c⟩ := charts j
      exact ⟨I,C,di,fi,tc,nc,cfg,e,c.toMatrix⟩
    · intro i
      obtain ⟨x,alg,A,B,basis,original,adjoint⟩ := columns i
      exact ⟨x,alg,residue_lift_of_columns analytic i (dual i) (τ x) A B basis original adjoint⟩

theorem ResolvedCoverFamily.integral {analytic : GeometricUniformisation}
    (h : ResolvedCoverFamily g d p analytic) (lang : Uniform) :
    IntegralTypes g d p := h.toMatrix.integral lang
theorem rigidity_of_resolved_covers (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (lang : Uniform)
    (charts : ∀ q : ℕ, ∀ [hq : Fact q.Prime], ResolvedCoverFamily g d q analytic) :
    FilteredFiniteness g d :=
  rigidity_from_original_and_images hg hd jacobian serre goel analytic semisimple
    lattices poincare quotients (fun q _ => (charts q).integral lang)

end Q473Plus





