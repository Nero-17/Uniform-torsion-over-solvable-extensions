import Q473Plus.Cad.AffineCoverDegree
import Q473Plus.Cad.FramedSpectrum
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad
local notation "Ω" => AlgebraicClosure ℚ
local notation "Qbase" => IntermediateField.adjoin ℚ (∅ : Set Ω)

theorem countable_qbar : Countable Ω := by
  classical
  have h : (⋃ p : Polynomial ℚ, ((p.aroots Ω).toFinset : Set Ω)).Countable :=
    Set.countable_iUnion fun _ => (Finset.finite_toSet _).countable
  apply Set.countable_univ_iff.mp
  refine h.mono ?_
  intro x _
  obtain ⟨p,hp,hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
  exact Set.mem_iUnion.mpr ⟨p,Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hp,hx⟩)⟩

variable   {S X Γ : Type} [TopologicalSpace S] [IrreducibleSpace S]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem number_field_cad (F : IntermediateField Qbase Ω) [NumberField F] (pt : X → S) (E : X → IntermediateField F Ω)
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
      (∀ x, Module.finrank F (E x) ≤ d → ∃ H ∈ R, ∃ a : Γ,
        (τ x).range = H.map (MulAut.conj a).toMonoidHom) ∧
      ∃ (Z : Set S) (b : ℕ), IsClosed Z ∧ Z ≠ univ ∧
        (∀ x, Module.finrank F (E x) ≤ d → pt x ∉ Z → IsOpen ((τ x).range : Set Γ)) ∧
        ∀ x, Module.finrank F (E x) ≤ d → IsOpen ((τ x).range : Set Γ) →
          (τ x).range.index ≤ b := by



  have : Countable Ω := countable_qbar
  have : Module.Finite Qbase F := Module.Finite.of_restrictScalars_finite ℚ Qbase F
  have ht : AlgebraicIndepOn ℚ id (∅ : Set Ω) :=
    algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ Ω).injective
  refine affine_cover_degree (p := p) pt E τ cont lang ∅ ht F (Module.finrank Qbase F)
    (Module.finrank_eq_rank Qbase F).symm.le d U op hn cov ?_
  intro i m hm hmd
  obtain ⟨I,C,dec,fin,top,noeth,cfg,ch⟩ := models i m hm hmd
  exact ⟨I,C,dec,fin,top,noeth,cfg,_,ch.marked⟩
end Q473Plus.Cad
