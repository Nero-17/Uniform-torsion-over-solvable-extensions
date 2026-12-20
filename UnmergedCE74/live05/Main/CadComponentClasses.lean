import Q473Plus.BettiTypes
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]


namespace Cad

theorem finiteClasses_components {A X D : Type} [Group A] [_root_.Finite D]
    (M : X → Subgroup A) (component : X → D)
    (localClasses : ∀ c, FiniteClasses (fun x : {x // component x = c} => M x.val) univ) :
    FiniteClasses M univ := by
  unfold FiniteClasses at localClasses
  choose S hs using localClasses
  refine ⟨⋃ c, S c, Set.finite_iUnion (fun c => (hs c).1), ?_⟩
  intro x _
  obtain ⟨H, hH, a, ha⟩ := (hs (component x)).2 ⟨x, rfl⟩ (Set.mem_univ _)
  exact ⟨H, Set.mem_iUnion.mpr ⟨component x, hH⟩, a, ha⟩

end Cad

theorem integralTypes_of_component_classes (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    {D : Type} [_root_.Finite D] (component : X → D)
    (classes : ∀ c, Cad.FiniteClasses
      (fun x : {x // component x = c} => (τ x.val).range) univ)
    (fibres : ∀ i, ∃ (x : X) (E : IntermediateField (k x) (AlgebraicClosure (k x)))
      (_ : FiniteDimensional (k x) E), Module.finrank (k x) E ≤ d ∧
      ∃ b : Ambient, ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
        E.fixingSubgroup.map (τ x)) : IntegralTypes g d p := by
  have all : Cad.FiniteClasses (fun x => (τ x).range) univ :=
    Cad.finiteClasses_components _ component classes
  obtain ⟨S,fin,cover⟩ := all
  apply integralTypes_of_specializations analytic dual S fin
  intro i
  obtain ⟨x,E,fd,deg,b,hb⟩ := fibres i
  obtain ⟨H,hH,a,ha⟩ := cover x (Set.mem_univ x)
  change (τ x).range = _ at ha
  let f := (MulAut.conj a⁻¹).toMonoidHom.comp (τ x)
  have eq : f.range = H := by
    change ((MulAut.conj a⁻¹).toMonoidHom.comp (τ x)).range = H
    rw [MonoidHom.range_comp,ha,Subgroup.map_map]
    have inv : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom =
        MonoidHom.id Ambient := by ext y; simp [MulAut.conj_apply,mul_assoc]
    rw [inv,Subgroup.map_id]
  subst H
  have cf : Continuous f := by
    change Continuous (fun y => a⁻¹ * τ x y * (a⁻¹)⁻¹)
    exact (continuous_const.mul (cont x)).mul continuous_const
  refine ⟨_,hH,k x,inferInstance,inferInstance,E,fd,deg,f.rangeRestrict,f.rangeRestrict_surjective,cf.subtype_mk _,a⁻¹*b,?_⟩
  have prod : (MulAut.conj (a⁻¹*b)).toMonoidHom.comp (zarhinRep analytic i (dual i)) =
      (MulAut.conj a⁻¹).toMonoidHom.comp ((MulAut.conj b).toMonoidHom.comp
        (zarhinRep analytic i (dual i))) := by
    ext y
    simp [MulAut.conj_apply,mul_assoc]
  rw [prod,MonoidHom.range_comp,hb,Subgroup.map_map]
  rfl
theorem integralTypes_of_component_betti (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    (cont : ∀ x, Continuous (τ x))
    {D : Type} [_root_.Finite D] (component : X → D)
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (lang : Uniform) (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d)
    (real : ∀ (c : D) (j : Fin (d+1)), BettiRealization
      (fun x : {x : {x // component x = c} // deg x.val = j.val} => (τ x.val.val).range) t K)
    (fibres : ∀ i, ∃ (x : X) (E : IntermediateField (k x) (AlgebraicClosure (k x)))
      (_ : FiniteDimensional (k x) E), Module.finrank (k x) E ≤ d ∧
      ∃ b : Ambient, ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
        E.fixingSubgroup.map (τ x)) : IntegralTypes g d p := by
  refine integralTypes_of_component_classes analytic dual k τ cont component ?_ fibres
  intro c
  apply Cad.degree_classes (fun x : {x // component x = c} => deg x.val) _ d (fun x => bound x.val)
  intro j
  obtain ⟨I,di,fi,C,G,ι,tc,nc,gg,ff,act,F,Ω,f,o,alg,cfg,A,E,σ,ρ,e,eq,he,hc,charts⟩ := real c j
  have h := Cad.configuration_classes p I cfg A E σ ρ e he hc lang t ht K (charts.toTower.toCharts r hr)
  rw [show (fun x => (ρ x).range) = (fun x => (τ x.val.val).range) from funext eq] at h
  exact h

end Q473Plus
