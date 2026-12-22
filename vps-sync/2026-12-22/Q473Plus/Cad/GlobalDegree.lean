import Q473Plus.Cad.MarkedSpectrum
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Countable k]
  {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  {S X Γ : Type} [TopologicalSpace S] [IrreducibleSpace S]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem global_arithmetic_degree (pt : X → S) (E : X → IntermediateField F Ω)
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
    ∃ R : Set (Subgroup Γ), R.Finite ∧
      (∀ x, Module.finrank F (E x) ≤ d → ∃ H ∈ R, ∃ a : Γ,
        (τ x).range = H.map (MulAut.conj a).toMonoidHom) ∧
      ∃ (Z : Set S) (b : ℕ), IsClosed Z ∧ Z ≠ univ ∧
        (∀ x, Module.finrank F (E x) ≤ d → pt x ∉ Z → IsOpen ((τ x).range : Set Γ)) ∧
        ∀ x, Module.finrank F (E x) ≤ d → IsOpen ((τ x).range : Set Γ) →
          (τ x).range.index ≤ b := by

  have h := arithmetic_degree (p := p) pt E τ cont lang t ht K r hr d
  refine (fun ⟨R,hR,rep,Z,_,hZ,hproper,op⟩ => ?_) (h ?_)
  swap
  · obtain ⟨b,hb⟩ := conjugacy_index_bound (fun x => (τ x).range)
      (fun x => Module.finrank F (E x) ≤ d) R hR rep
    exact ⟨R,hR,rep,Z,b,hZ,hproper,fun x hx h => (op x hx h).1,hb⟩
  intro m hm hmd
  obtain ⟨I,C,dec,fin,top,noeth,cfg,e,ch⟩ := models m hm hmd
  exact ⟨I,C,dec,fin,top,noeth,cfg,e,ch.spectrum,(ch.incidence r hr).toModels lang ht⟩
end Q473Plus.Cad
