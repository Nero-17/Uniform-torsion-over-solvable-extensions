import Q473Plus.Cad.SpectrumModelCharts
import Q473Plus.Cad.DenseEvaluation
import Q473Plus.Cad.BoundedDegree
import Q473Plus.FrameInduction
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Countable k]
  {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  {S X Γ : Type} [TopologicalSpace S] [IrreducibleSpace S]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {p : ℕ} [Fact p.Prime]

def IncidenceModels {C : Type} [TopologicalSpace C] (cfg : X → C) (pt : X → S)
    (E : X → IntermediateField F Ω) (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ) : Prop :=
    ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      (∀ U : Set C, IsOpen U → ((Z : Set C) ∩ U).Nonempty →
        Dense (pt '' {x | ¬ IsOpen ((τ x).range : Set Γ) ∧ cfg x ∈ (Z : Set C) ∩ U})) →
      ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
        ∀ x, cfg x ∈ (Z : Set C) ∩ V → Nonempty (DenseEvaluation
          (fun y : {z | ¬ IsOpen ((τ z).range : Set Γ) ∧ cfg z ∈ (Z : Set C) ∩ V} => pt y.val)
          (E x) (τ x))

set_option maxHeartbeats 1000000 in
theorem arithmetic_degree (pt : X → S) (E : X → IntermediateField F Ω)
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
        SpectrumModelCharts p I cfg (fun x => (configurationRep (E x.val) (e x) (τ x.val)).range) t K ∧
        IncidenceModels cfg (fun x => pt x.val) (fun x => E x.val) (fun x => τ x.val)) :
    ∃ R : Set (Subgroup Γ), R.Finite ∧
      (∀ x, Module.finrank F (E x) ≤ d → ∃ H ∈ R, ∃ a : Γ,
        (τ x).range = H.map (MulAut.conj a).toMonoidHom) ∧
      ∃ (Z : Set S) (b : ℕ), IsClosed Z ∧ Z ≠ univ ∧
        ∀ x, Module.finrank F (E x) ≤ d → pt x ∉ Z →
          IsOpen ((τ x).range : Set Γ) ∧ (τ x).range.index ≤ b := by
  have closed (x : X) : IsClosed ((τ x).range : Set Γ) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range (cont x)).isClosed
  refine ?_
  suffices h : ∃ R : Set (Subgroup Γ), R.Finite ∧
      (∀ x, Module.finrank F (E x) ≤ d → ∃ H ∈ R, ∃ a : Γ,
        (τ x).range = H.map (MulAut.conj a).toMonoidHom) ∧
      ∃ U : Set S, IsOpen U ∧ U.Nonempty ∧
        ∀ x, Module.finrank F (E x) ≤ d → pt x ∈ U → IsOpen ((τ x).range : Set Γ) by
    obtain ⟨R,hR,rep,U,hu,hn,op⟩ := h
    obtain ⟨b,hb⟩ := conjugacy_index_bound (fun x => (τ x).range)
      (fun x => Module.finrank F (E x) ≤ d) R hR rep
    refine ⟨R,hR,rep,Uᶜ,b,hu.isClosed_compl,?_,?_⟩
    · obtain ⟨u,hum⟩ := hn
      exact fun h => (show u ∈ Uᶜ from h.symm ▸ mem_univ u) hum
    · intro x hx h
      have ho := op x hx (not_not.mp h)
      exact ⟨ho,hb x hx ho⟩
  apply bounded_degree_images (fun x => Module.finrank F (E x)) (fun x => Module.finrank_pos)
    pt (fun x => (τ x).range) d
  intro m hm hmd
  obtain ⟨I,C,dec,fin,top,noeth,cfg,e,ch,step⟩ := models m hm hmd
  let Y := {x // Module.finrank F (E x) = m}
  letI := frameAction (Fin m) Γ
  obtain ⟨R,hR,rep⟩ := configuration_classes p I cfg (frameStalk (Fin m) Γ)
    (fun x : Y => E x.val) (fun x => configurationRep (E x.val) (e x) (τ x.val))
    (fun x => τ x.val) e (fun x => (frame_galois (E x.val) (e x) (τ x.val)).choose_spec.1)
    (fun x => (frame_galois (E x.val) (e x) (τ x.val)).choose_spec.2) lang t ht K
    (ch.toArithmetic.toEtale.toPeriod.toAffine.toResolved.toMatrix.toCongruence.toTower.toCharts r hr)
  obtain ⟨U,hu,hn,op⟩ := dense_specialization cfg (fun x : Y => pt x.val)
    (fun x => E x.val) (fun x => τ x.val) (fun x => closed x.val) step
  exact ⟨R,hR,fun x hx => rep ⟨x,hx⟩ (mem_univ _),U,hu,hn,fun x hx => op ⟨x,hx⟩⟩
end Q473Plus.Cad
