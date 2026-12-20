import Q473Plus.Cad.NumberFieldCad
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad
local notation "Ω" => AlgebraicClosure ℚ
local notation "Qbase" => IntermediateField.adjoin ℚ (∅ : Set Ω)

variable   {S X Γ : Type} [TopologicalSpace S] [IrreducibleSpace S]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {p : ℕ} [Fact p.Prime]

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 1500000 in
theorem number_field_cad_absolute_family (F : IntermediateField Qbase Ω) [NumberField F] (pt : X → S) (E : X → IntermediateField F Ω)
    [∀ x, FiniteDimensional F (E x)]
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ) (cont : ∀ x, Continuous (τ x))
    (lang : Uniform)
    (d : ℕ)
    {J : Type} [Finite J] (U : J → Set S) (op : ∀ i, IsOpen (U i))
    (hn : ∀ i, (U i).Nonempty) (cov : ∀ z, ∃ i, z ∈ U i)
    (models : ∀ i, ∀ m, 0 < m → m ≤ d →
      ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I) (_ : TopologicalSpace C)
        (_ : NoetherianSpace C)
        (cfg : {x : ↥(pt ⁻¹' U i) // Module.finrank F (E x.val) = m} → C),
        FramedSpectrum p I cfg (fun x => (⟨pt x.val.val,x.val.property⟩ : ↥(U i)))
          (fun x => E x.val.val) (fun x => τ x.val.val)
          (fun x => Fintype.equivFinOfCardEq ((AlgHom.card F (E x.val.val) Ω).trans x.property))
          (∅ : Set Ω) F) :
    ∃ R : Set (Subgroup Γ), R.Finite ∧
      (∀ x, Module.finrank ℚ (E x) ≤ d → ∃ H ∈ R, ∃ a : Γ,
        (τ x).range = H.map (MulAut.conj a).toMonoidHom) ∧
      ∃ (Z : Set S) (b : ℕ), IsClosed Z ∧ Z ≠ univ ∧
        (∀ x, Module.finrank ℚ (E x) ≤ d → pt x ∉ Z → IsOpen ((τ x).range : Set Γ)) ∧
        ∀ x, Module.finrank ℚ (E x) ≤ d → IsOpen ((τ x).range : Set Γ) →
          (τ x).range.index ≤ b := by
  obtain ⟨R,fin,cover,Z,b,closed,proper,opened,index⟩ :=
    number_field_cad (p := p) F pt E τ cont lang d U op hn cov models
  have rel : ∀ x, Module.finrank ℚ (E x) ≤ d → Module.finrank F (E x) ≤ d := by
    intro x hx
    rw [← Module.finrank_mul_finrank ℚ F (E x)] at hx
    exact (Nat.le_mul_of_pos_left _ (Module.finrank_pos : 0 < Module.finrank ℚ F)).trans hx
  exact ⟨R,fin,fun x hx => cover x (rel x hx),Z,b,closed,proper,
    fun x hx => opened x (rel x hx),fun x hx => index x (rel x hx)⟩

end Q473Plus.Cad

