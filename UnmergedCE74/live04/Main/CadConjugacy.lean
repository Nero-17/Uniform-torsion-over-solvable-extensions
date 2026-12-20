import Q473Plus.BettiTypes

namespace Q473Plus.Cad

/-- Choose representatives among the actual specializations. The conjugating
element transports the image at x to the image at the chosen point y. -/
theorem actual_specialization_representatives473 {X G : Type*} [Group G]
    (L : X → Subgroup G) (Y : Set X) (h : FiniteClasses L Y) :
    ∃ T : Set X, T.Finite ∧ T ⊆ Y ∧ ∀ x ∈ Y, ∃ y ∈ T, ∃ a : G,
      (L x).map (MulAut.conj a).toMonoidHom = L y := by
  classical
  obtain ⟨R, fin, cover⟩ := h
  let U := {H ∈ R | ∃ y ∈ Y, ∃ b : G, L y = H.map (MulAut.conj b).toMonoidHom}
  have fu : U.Finite := fin.subset fun _ hU => hU.1
  letI := fu.fintype
  have hit : ∀ H : U, ∃ y ∈ Y, ∃ b : G,
      L y = H.val.map (MulAut.conj b).toMonoidHom := fun H => H.property.2
  choose y hy b hb using hit
  refine ⟨Set.range y, Set.finite_range y, ?_, ?_⟩
  · rintro _ ⟨H, rfl⟩
    exact hy H
  intro x hx
  obtain ⟨H, hH, a, ha⟩ := cover x hx
  let t : U := ⟨H, hH, x, hx, a, ha⟩
  refine ⟨y t, ⟨t, rfl⟩, b t * a⁻¹, ?_⟩
  have comp : (MulAut.conj (b t * a⁻¹)).toMonoidHom.comp
      (MulAut.conj a).toMonoidHom = (MulAut.conj (b t)).toMonoidHom := by
    ext z
    simp [MulAut.conj_apply, mul_assoc]
  rw [ha, Subgroup.map_map, comp]
  exact (hb t).symm

end Q473Plus.Cad
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]


theorem betti_actual_representatives473
    {X : Type}
    (k : X → Type) [∀ x, Field (k x)] [∀ x, NumberField (k x)]
    (τ : ∀ x, (AlgebraicClosure (k x) ≃ₐ[k x] AlgebraicClosure (k x)) →* Ambient)
    {B : Type} [Field B] [IsAlgClosed B] [CharZero B]
    (lang : Uniform) (t : Set B) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) B)
    [IsGalois K B] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (deg : X → ℕ) (bound : ∀ x, deg x ≤ d)
    (real : ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // deg x = j.val} => (τ x.val).range) t K)
    : ∃ T : Set X, T.Finite ∧ T ⊆ Set.univ ∧ ∀ x ∈ Set.univ, ∃ y ∈ T, ∃ a : Ambient,
      (τ x).range.map (MulAut.conj a).toMonoidHom = (τ y).range := by
  have all : Cad.FiniteClasses (fun x => (τ x).range) univ := by
    apply Cad.degree_classes deg _ d bound
    intro j
    obtain ⟨I,di,fi,C,G,ι,tc,nc,gg,ff,act,F,Ω,f,o,alg,cfg,A,E,σ,ρ,e,eq,he,hc,charts⟩ := real j
    have h := Cad.configuration_classes p I cfg A E σ ρ e he hc lang t ht K (charts.toTower.toCharts r hr)
    rw [show (fun x => (ρ x).range) = (fun x => (τ x.val).range) from funext eq] at h
    exact h
  exact Cad.actual_specialization_representatives473 _ _ all
end Q473Plus
