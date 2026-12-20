import AtlasStrat23Square
import AtlasStrat23FibreOpen

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload CategoryTheory AlgebraicGeometry MvPolynomial Topology Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K B T : Type} [Field K]

theorem closedFibreDrop {G H : GeometricFamily K} (j : H.X ⟶ G.X)
    [IsClosedImmersion j] (p : H.B ⟶ G.B) (sq : j ≫ G.π = H.π ≫ p)
    (h : Good H) {s : ℕ} (small : s < (size G).1)
    (irr : ∀ b ∈ H.base, IrreducibleSpace ↥(G.π ⁻¹' {p b}))
    (dim : ∀ b ∈ H.base, topologicalKrullDim ↥(G.π ⁻¹' {p b}) ≤ s)
    (proper : ∀ b ∈ H.base, ∃ x : ↥(G.π ⁻¹' {p b}), x.val ∉ Set.range j) :
    (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G) := by
  refine fibreOpenDrop h small p irr dim ?_
  intro b hb
  obtain ⟨x,hx⟩ := proper b hb
  have emb := j.isClosedEmbedding
  refine ⟨Subtype.val ⁻¹' (Set.range j)ᶜ,
    emb.isClosed_range.isOpen_compl.preimage continuous_subtype_val, ⟨x,hx⟩,?_⟩
  let f : ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) → ↥(G.π ⁻¹' {p b}) :=
    fun y => ⟨j y.val.val, by
      change G.π (j y.val.val) = p b
      have e : H.π y.val.val = b := y.val.property
      rw [← Scheme.Hom.comp_apply, sq, Scheme.Hom.comp_apply, e]⟩
  refine ⟨f,?_,fun y hy => hy ⟨y.val.val,rfl⟩⟩
  apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
  exact emb.isEmbedding.isInducing.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)

variable (E H : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)

theorem cutIdealLe : chartIdeal E g ≤ chartIdeal (E ++ H) g := by
  apply Ideal.span_mono
  apply Set.insert_subset_insert
  exact Set.image_mono (fun p hp => List.mem_append.mpr (Or.inl hp))

noncomputable def cutMap : (chartFamily (E ++ H) g).X ⟶ (chartFamily E g).X :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (cutIdealLe E H g)))

theorem cutMapClosed : IsClosedImmersion (cutMap E H g) := by
  unfold cutMap
  apply IsClosedImmersion.spec_of_surjective
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk (chartIdeal E g) x,rfl⟩

theorem cutMapSquare : cutMap E H g ≫ (chartFamily E g).π = (chartFamily (E ++ H) g).π := by
  let u (L : List (MvPolynomial (B ⊕ T) K)) :=
    ((Ideal.Quotient.mkₐ K (chartIdeal L g)).comp
      (rename (fun b : B => some (Sum.inl b)))).toRingHom
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (cutIdealLe E H g))) ≫
    Spec.map (CommRingCat.ofHom (u E)) = Spec.map (CommRingCat.ofHom (u (E ++ H)))
  rw [← Spec.map_comp]
  rfl

#print axioms closedFibreDrop
#print axioms cutMapClosed
end Q473Plus.Effect.FiniteProof.Strat23Support
