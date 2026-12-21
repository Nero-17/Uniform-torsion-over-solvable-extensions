import Mathlib

namespace Q473.Strata
open TopologicalSpace Topology
set_option maxHeartbeats 2400000

theorem finiteClosedCoverDim65 {X : Type*} [TopologicalSpace X]
    (S : Finset (Set X)) (U : Set X) (d : ℕ)
    (closed : ∀ C ∈ S, IsClosed C) (cover : ∀ x : X, ∃ C ∈ S, x ∈ C)
    (pieces : ∀ C ∈ S, topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ : Set ↥C) < d) :
    topologicalKrullDim ↥(Uᶜ : Set X) < d := by
  classical
  apply lt_of_not_ge
  intro large
  obtain ⟨p,hp⟩ := Order.le_krullDim_iff.mp
    (show (d : WithBot ℕ∞) ≤ Order.krullDim (IrreducibleCloseds ↥(Uᶜ : Set X)) from large)
  have ir := p.last.isIrreducible.image (Subtype.val : ↥(Uᶜ : Set X) → X)
    continuous_subtype_val.continuousOn
  obtain ⟨C,hC,hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp ir S closed
    (by
      rintro _ ⟨x,_,rfl⟩
      obtain ⟨A,hA,hm⟩ := cover x.val
      exact ⟨A,hA,hm⟩)
  let T : Set ↥(Uᶜ : Set X) := Subtype.val ⁻¹' C
  have hin (i : Fin (p.length + 1)) : (p i : Set ↥(Uᶜ : Set X)) ⊆ T := by
    intro x hx
    have hle : p i ≤ p.last := p.monotone (Fin.le_last i)
    exact hsub ⟨x,hle hx,rfl⟩
  have irr (i : Fin (p.length + 1)) :
      IsIrreducible (Subtype.val ⁻¹' (p i : Set ↥(Uᶜ : Set X)) : Set ↥T) := by
    constructor
    · obtain ⟨x,hx⟩ := (p i).isIrreducible.nonempty
      exact ⟨⟨x,hin i hx⟩,hx⟩
    · intro A B hA hB
      obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hA
      obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hB
      rintro ⟨x,hx,hxV⟩ ⟨y,hy,hyW⟩
      obtain ⟨z,hz,hzV,hzW⟩ := (p i).isIrreducible.isPreirreducible V W hV hW
        ⟨x.val,hx,hxV⟩ ⟨y.val,hy,hyW⟩
      exact ⟨⟨z,hin i hz⟩,hz,hzV,hzW⟩
  let f : Fin (p.length + 1) → IrreducibleCloseds ↥T := fun i =>
    ⟨_,irr i,(p i).isClosed.preimage continuous_subtype_val⟩
  have strict : StrictMono f := by
    intro i j hij
    have hlt := p.strictMono hij
    refine lt_of_le_not_ge (fun _ hx => hlt.le hx) ?_
    intro rev
    apply hlt.not_ge
    intro x hx
    exact rev (show (⟨x,hin j hx⟩ : ↥T) ∈ f j from hx)
  have lower : (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥T :=
    Order.le_krullDim_iff.mpr ⟨LTSeries.mk p.length f strict,hp⟩
  let swap : ↥T → ↥(Subtype.val ⁻¹' Uᶜ : Set ↥C) :=
    fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  have emb : IsInducing swap := by
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    change IsInducing ((Subtype.val : ↥(Uᶜ : Set X) → X) ∘
      (Subtype.val : ↥T → ↥(Uᶜ : Set X)))
    exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  exact (pieces C hC).not_ge (lower.trans emb.topologicalKrullDim_le)

end Q473.Strata

