import Q473Plus.ResidueCharts
import Q473Plus.ResidueFibre
import Q473Plus.Cad.CongruenceCharts
import Q473Plus.TowerTypes

namespace Q473Plus
open Cad TopologicalSpace
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

/-- The Tower realization required at all residue degrees.  Each degree
can use a different configuration space and a different matrix size. -/
theorem congruence_by_degree {F Ω X : Type} [Field F] [Field Ω] [Algebra F Ω]
    [IsGalois F Ω] (E : X → IntermediateField F Ω)
    (u : ∀ x, AlgebraicClosure (E x) ≃ₐ[E x] Ω)
    (τ : ∀ x, (AlgebraicClosure (E x) ≃ₐ[E x] AlgebraicClosure (E x)) →* Ambient)
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {t : Set k}
    {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (deg : X → ℕ)
    (charts : ∀ j : Fin (d+1),
      ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
        (_ : TopologicalSpace C) (_ : NoetherianSpace C)
        (cfg : {x // deg x = j.val} → C)
        (e : ∀ x : {x // deg x = j.val}, (E x.val →ₐ[F] Ω) ≃ Fin j.val),
      CongruenceCharts p I cfg
        (fun x => (configurationRep (E x.val) (e x)
          ((τ x.val).comp (residueTransport (E x.val) (u x.val)))).range) t K) :
    ∀ j : Fin (d+1), TowerRealization
      (fun x : {x // deg x = j.val} => (τ x.val).range) t K := by
  intro j
  obtain ⟨I,C,di,fi,tc,nc,cfg,e,h⟩ := charts j
  let Y := {x // deg x = j.val}
  let R := fun x : Y => (τ x.val).comp (residueTransport (E x.val) (u x.val))
  refine ⟨I,di,fi,C,Frames (Fin j.val) Ambient,Fin j.val,tc,nc,
    inferInstance,inferInstance,frameAction (Fin j.val) Ambient,F,Ω,inferInstance,
    inferInstance,inferInstance,cfg,frameStalk (Fin j.val) Ambient,fun x => E x.val,
    fun x => configurationRep (E x.val) (e x) (R x),R,e,?_,
    fun x => (frame_galois (E x.val) (e x) (R x)).choose_spec.1,
    fun x => (frame_galois (E x.val) (e x) (R x)).choose_spec.2,h.toTower⟩
  intro x
  ext a
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨residueTransport (E x.val) (u x.val) s, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨b, rfl⟩ := residueTransport_surjective (E x.val) (u x.val) s
    exact ⟨b,rfl⟩
end Q473Plus


open UniformBombieriLang.UniformPoints.PointBounds
namespace Q473Plus
open Cad TopologicalSpace Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge
open Q473.Variety Q473.DepthBridge Q473.Division Q473.CountBridge Q473.Height

variable {g d p : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

inductive CongruenceFamily (g d p : ℕ) [Fact p.Prime]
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
      CongruenceCharts p I cfg
        (fun x => (configurationRep (E x.val) (e x)
          ((τ x.val).comp (residueTransport (E x.val) (u x.val)))).range) t K)
    (lift : ∀ i : Member g d, ∃ (x : X) (_ : Algebra (E x) i.K)
        (f : i.K →ₐ[E x] AlgebraicClosure (E x))
        (a : AlgebraicClosure i.K ≃+* AlgebraicClosure (E x))
        (b : Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]),
        (∀ z, a (algebraMap i.K _ z) = f z) ∧
        ∀ (s : AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)
          (v : AlgebraicClosure (E x) ≃ₐ[E x] AlgebraicClosure (E x)),
          (∀ z, a (s z) = v (a z)) →
          b * zarhinRep analytic i (dual i) s = τ x v * b) :
    CongruenceFamily g d p analytic

theorem CongruenceFamily.integral {analytic : GeometricUniformisation}
    (h : CongruenceFamily g d p analytic) (lang : Uniform) :
    IntegralTypes g d p := by
  cases h with
  | family dual E u τ cont t ht K r hr deg bound charts lift =>
    have real := congruence_by_degree E u τ deg charts
    apply integralTypes_of_towers analytic dual (fun x => ↥(E x)) τ cont
      lang t ht K r hr deg bound real
    intro i
    obtain ⟨x,alg,f,a,b,ha,comm⟩ := lift i
    obtain ⟨L,fd,bd,eq⟩ := residue_fibre i.degree f a ha
      (zarhinRep analytic i (dual i)) (τ x) b comm
    exact ⟨x,L,fd,bd,b,eq⟩

theorem rigidity_of_congruence_charts (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (lang : Uniform)
    (charts : ∀ q : ℕ, ∀ [hq : Fact q.Prime], CongruenceFamily g d q analytic) :
    FilteredFiniteness g d :=
  rigidity_from_original_and_images hg hd jacobian serre goel analytic semisimple
    lattices poincare quotients (fun q _ => (charts q).integral lang)

end Q473Plus


