import Q473Plus.BettiTypes
import Q473Plus.Cad.GlobalDegree
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]


theorem cad_integralTypes_and_index (analytic : GeometricUniformisation)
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
    (fibres : ∀ i, ∃ (x : X) (E : IntermediateField (k x) (AlgebraicClosure (k x)))
      (_ : FiniteDimensional (k x) E), Module.finrank (k x) E ≤ d ∧
      ∃ b : Ambient, ((MulAut.conj b).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
        E.fixingSubgroup.map (τ x)) : IntegralTypes g d p ∧
      ∃ b : ℕ, ∀ x, IsOpen ((τ x).range : Set Ambient) → (τ x).range.index ≤ b := by
  have all : Cad.FiniteClasses (fun x => (τ x).range) univ := by
    apply Cad.degree_classes deg _ d bound
    intro j
    obtain ⟨I,di,fi,C,G,ι,tc,nc,gg,ff,act,F,Ω,f,o,alg,cfg,A,E,σ,ρ,e,eq,he,hc,charts⟩ := real j
    have h := Cad.configuration_classes p I cfg A E σ ρ e he hc lang t ht K (charts.toTower.toCharts r hr)
    rw [show (fun x => (ρ x).range) = (fun x => (τ x.val).range) from funext eq] at h
    exact h
  obtain ⟨S,fin,cover⟩ := all
  refine ⟨?_, ?_⟩
  · apply integralTypes_of_specializations analytic dual S fin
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
  · obtain ⟨b,hb⟩ := Cad.conjugacy_index_bound (fun x => (τ x).range)
      (fun x => x ∈ (Set.univ : Set X)) S fin cover
    exact ⟨b, fun x => hb x (Set.mem_univ x)⟩

end Q473Plus
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Countable k]
  {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  {S X Γ : Type} [TopologicalSpace S] [IrreducibleSpace S]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem cad_open_index_attained (pt : X → S) (E : X → IntermediateField F Ω)
    [∀ x, FiniteDimensional F (E x)]
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ) (cont : ∀ x, Continuous (τ x))
    (lang : Uniform) (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    [IsGalois K k] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (d : ℕ)
    (models : ∀ m, 0 < m → m ≤ d →
      ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I) (_ : TopologicalSpace C)
        (_ : NoetherianSpace C) (cfg : {x // Module.finrank F (E x) = m} → C)
        (e : ∀ x : {x // Module.finrank F (E x) = m}, (E x.val →ₐ[F] Ω) ≃ Fin m),
        MarkedSpectrum p I cfg (fun x => pt x.val) (fun x => E x.val) (fun x => τ x.val)
          (fun x => (configurationRep (E x.val) (e x) (τ x.val)).range) t K) :
    ∃ b : ℕ, (∀ x, Module.finrank F (E x) ≤ d → IsOpen ((τ x).range : Set Γ) →
        (τ x).range.index ≤ b) ∧
      (b = 0 ∨ ∃ x, Module.finrank F (E x) ≤ d ∧ IsOpen ((τ x).range : Set Γ) ∧
        (τ x).range.index = b) := by
  classical
  obtain ⟨_,_,_,_,n,_,_,_,hn⟩ :=
    global_arithmetic_degree (p := p) pt E τ cont lang t ht K r hr d models
  let P := fun m : ℕ => ∃ x, Module.finrank F (E x) ≤ d ∧
    IsOpen ((τ x).range : Set Γ) ∧ (τ x).range.index = m
  by_cases h : ∃ x, Module.finrank F (E x) ≤ d ∧ IsOpen ((τ x).range : Set Γ)
  · obtain ⟨x,hx,ho⟩ := h
    refine ⟨Nat.findGreatest P n, ?_, Or.inr ?_⟩
    · intro y hy hyo
      exact Nat.le_findGreatest (hn y hy hyo) ⟨y,hy,hyo,rfl⟩
    · change P (Nat.findGreatest P n)
      exact Nat.findGreatest_spec (hn x hx ho) ⟨x,hx,ho,rfl⟩
  · exact ⟨0, fun x hx ho => (h ⟨x,hx,ho⟩).elim, Or.inl rfl⟩

end Q473Plus.Cad
