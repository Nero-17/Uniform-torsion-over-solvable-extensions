import CadOpenCover
import Q473Plus.Cad.NumberFieldCad
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad
local notation "Ω" => AlgebraicClosure ℚ
local notation "Qbase" => IntermediateField.adjoin ℚ (∅ : Set Ω)

variable {S X Γ : Type} [TopologicalSpace S]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {p : ℕ} [Fact p.Prime]

def ChartSpectra (p : ℕ) [Fact p.Prime] (F : IntermediateField Qbase Ω) [NumberField F]
    (pt : X → S) (E : X → IntermediateField F Ω) [∀ x, FiniteDimensional F (E x)]
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ) (d : ℕ) {J : Type} (U : J → Set S) : Prop :=
  ∀ i, ∀ m, 0 < m → m ≤ d →
      ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I) (_ : TopologicalSpace C)
        (_ : NoetherianSpace C)
        (cfg : {x : ↥(pt ⁻¹' U i) // Module.finrank F (E x.val) = m} → C),
        FramedSpectrum p I cfg (fun x => (⟨pt x.val.val,x.val.property⟩ : ↥(U i)))
          (fun x => E x.val.val) (fun x => τ x.val.val)
          (fun x => Fintype.equivFinOfCardEq ((AlgHom.card F (E x.val.val) Ω).trans x.property))
          (∅ : Set Ω) F

set_option maxHeartbeats 1800000 in
theorem number_field_cad_components [Nonempty S]
    (F : IntermediateField Qbase Ω) [NumberField F] (pt : X → S)
    (E : X → IntermediateField F Ω) [∀ x, FiniteDimensional F (E x)]
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ) (cont : ∀ x, Continuous (τ x))
    (lang : Uniform) (d : ℕ) {D : Type} [Finite D] (U : D → Set S)
    (op : ∀ i, IsOpen (U i)) (cov : ∀ s, ∃ i, s ∈ U i)
    [∀ i, IrreducibleSpace ↥(U i)]
    (models : ∀ i, ∃ (J : Type) (_ : Finite J) (V : J → Set ↥(U i)),
      (∀ j, IsOpen (V j)) ∧ (∀ j, (V j).Nonempty) ∧ (∀ z, ∃ j, z ∈ V j) ∧
      ChartSpectra p F (fun x : ↥(pt ⁻¹' U i) => (⟨pt x.val,x.property⟩ : ↥(U i)))
        (fun x => E x.val) (fun x => τ x.val) d V) :
    FiniteClasses (fun x => (τ x).range) {x | Module.finrank F (E x) ≤ d} ∧
    (∃ Z : Set S, IsClosed Z ∧ Z ≠ univ ∧ Dense Zᶜ ∧
      ∀ x, Module.finrank F (E x) ≤ d → ¬ IsOpen ((τ x).range : Set Γ) → pt x ∈ Z) ∧
    ∃ b : ℕ, ∀ x, Module.finrank F (E x) ≤ d → IsOpen ((τ x).range : Set Γ) →
      (τ x).range.index ≤ b := by
  classical
  have chart (i : D) :
      FiniteClasses (fun x => (τ x).range) {x | Module.finrank F (E x) ≤ d ∧ pt x ∈ U i} ∧
      ∃ W : Set S, IsOpen W ∧ U i ⊆ closure (U i ∩ W) ∧
        ∀ x, Module.finrank F (E x) ≤ d → pt x ∈ U i ∩ W → IsOpen ((τ x).range : Set Γ) := by
    obtain ⟨J, fj, V, ov, nv, cv, model⟩ := models i
    obtain ⟨R, fin, rep, Z, b, closed, proper, good, _⟩ :=
      number_field_cad (p := p) F
        (fun x : ↥(pt ⁻¹' U i) => (⟨pt x.val,x.property⟩ : ↥(U i)))
        (fun x => E x.val) (fun x => τ x.val) (fun x => cont x.val)
        lang d V ov nv cv model
    refine ⟨⟨R,fin,fun x hx => rep ⟨x,hx.2⟩ hx.1⟩, ?_⟩
    obtain ⟨W,ow,eq⟩ := isOpen_induced_iff.mp closed.isOpen_compl
    have nz : Zᶜ.Nonempty := Set.nonempty_compl.mpr proper
    refine ⟨W,ow,?_,?_⟩
    · intro s hs
      rw [mem_closure_iff]
      intro T ot st
      have hit := PreirreducibleSpace.isPreirreducible_univ
        (Subtype.val ⁻¹' T : Set ↥(U i)) Zᶜ (ot.preimage continuous_subtype_val)
        closed.isOpen_compl ⟨⟨s,hs⟩, Set.mem_univ _,st⟩ (by simpa using nz)
      obtain ⟨y,hy⟩ := hit
      have both : y ∈ (Subtype.val ⁻¹' T : Set ↥(U i)) ∩ Zᶜ := by
        simpa [Set.inter_assoc] using hy
      have wy := both.2
      rw [← eq] at wy
      exact ⟨y.val,both.1,y.property,wy⟩
    · intro x hd hx
      apply good ⟨x,hx.1⟩ hd
      change (⟨pt x,hx.1⟩ : ↥(U i)) ∈ Zᶜ
      rw [← eq]
      exact hx.2
  exact bounded_images_open_cover pt (fun x => (τ x).range)
    (fun x => Module.finrank F (E x)) d U op cov (fun i => (chart i).1) (fun i => (chart i).2)

end Q473Plus.Cad

