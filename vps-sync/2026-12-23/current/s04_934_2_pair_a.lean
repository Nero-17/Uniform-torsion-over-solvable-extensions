import Mathlib
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Topology
noncomputable section
namespace Q473.CE74.SmoothPieces934A

universe u
variable {T : Type*} [TopologicalSpace T]

/-- A chain of the ambient maximum length ending in this component. -/
def TopPiece (r : ℕ) (Z : Set T) : Prop :=
  ∃ q : LTSeries (IrreducibleCloseds T), q.length = r ∧ (q.last : Set T) = Z

def exclusive (Z : Set T) : Set T :=
  (⋃₀ (irreducibleComponents T \ {Z}))ᶜ

theorem exclusive_subset {Z : Set T} : exclusive Z ⊆ Z := by
  classical
  intro x hx
  by_cases e : irreducibleComponent x = Z
  · rw [← e]
    exact mem_irreducibleComponent
  exact False.elim (hx (Set.mem_sUnion_of_mem mem_irreducibleComponent
    ⟨irreducibleComponent_mem_irreducibleComponents x, e⟩))

theorem exclusive_open [NoetherianSpace T] (Z : Set T) : IsOpen (exclusive Z) := by
  unfold exclusive
  rw [isOpen_compl_iff, Set.sUnion_eq_biUnion]
  exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
    (fun W hW => isClosed_of_mem_irreducibleComponents W hW.1)

theorem exclusive_disjoint {Z W : Set T} (hw : W ∈ irreducibleComponents T) (hne : W ≠ Z) :
    Disjoint (exclusive Z) (exclusive W) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hx (Set.mem_sUnion_of_mem (exclusive_subset hy) ⟨hw,hne⟩)

theorem drop {r : ℕ} (dim : topologicalKrullDim T ≤ r)
    {U : Set T} (op : IsOpen U)
    (hit : ∀ Z ∈ irreducibleComponents T, TopPiece r Z → (Z ∩ U).Nonempty) :
    topologicalKrullDim ↥(Uᶜ : Set T) < r := by
  apply krullDim_lt_coe_iff.mpr
  intro l
  let g := IrreducibleCloseds.map (Subtype.val : ↥(Uᶜ : Set T) → T) continuous_subtype_val
  let q := l.map g (IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal)
  have b : q.length ≤ r := Nat.cast_le.mp ((LTSeries.length_le_krullDim q).trans dim)
  by_cases eq : q.length = r
  · obtain ⟨Z,hZ,sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (q.last : Set T) q.last.isIrreducible
    let full : IrreducibleCloseds T := ⟨Z,hZ.1,isClosed_of_mem_irreducibleComponents _ hZ⟩
    have h : q.last < full := by
      refine lt_of_le_not_ge (show (q.last : Set T) ⊆ Z from sub) ?_
      intro rev
      obtain ⟨x,hx,hu⟩ := hit Z hZ ⟨q,eq,Set.Subset.antisymm sub rev⟩
      have mem := rev (show x ∈ full from hx)
      change x ∈ closure (Subtype.val '' (l.last : Set ↥(Uᶜ : Set T))) at mem
      exact (closure_minimal (Set.image_subset_iff.mpr (fun z _ => z.property))
        op.isClosed_compl mem) hu
    exact Nat.cast_le.mp ((LTSeries.length_le_krullDim (q.snoc full h)).trans dim)
  · exact lt_of_le_of_ne b eq

theorem pieces {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [IsReduced X]
    (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation f] [QuasiCompact f]
    {r : ℕ} (dim : topologicalKrullDim X ≤ r) :
    ∃ W : irreducibleComponents X → X.Opens,
      (∀ Z, (W Z : Set X) ⊆ Z.val) ∧
      (∀ Z, Smooth ((W Z).ι ≫ f)) ∧
      (∀ Z, (W Z : Set X).Nonempty ↔ TopPiece r Z.val) ∧
      (∀ Z Y, Z ≠ Y → Disjoint (W Z : Set X) (W Y : Set X)) ∧
      topologicalKrullDim ↥((⋃ Z, (W Z : Set X))ᶜ : Set X) < r := by
  classical
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : AlgebraicGeometry.IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  let W : irreducibleComponents X → X.Opens := fun Z =>
    ⟨{x | TopPiece r Z.val} ∩ (exclusive Z.val ∩ (f.smoothLocus : Set X)),
      (show IsOpen {x : X | TopPiece r Z.val} by
        by_cases h : TopPiece r Z.val <;> simp [h]).inter ((exclusive_open _).inter f.smoothLocus.isOpen)⟩
  have sub (Z : irreducibleComponents X) : (W Z : Set X) ⊆ Z.val :=
    fun _ h => exclusive_subset h.2.1
  have ne (Z : irreducibleComponents X) : (W Z : Set X).Nonempty ↔ TopPiece r Z.val := by
    refine ⟨fun ⟨_,h⟩ => h.1, fun h => ?_⟩
    have cl : closure (exclusive Z.val) = Z.val :=
      closure_sUnion_irreducibleComponents_sdiff_singleton
        NoetherianSpace.finite_irreducibleComponents _ Z.property
    have hn : (exclusive Z.val).Nonempty := by
      contrapose! cl
      rw [cl, closure_empty, ← Set.nonempty_iff_empty_ne]
      exact Z.property.1.nonempty
    obtain ⟨x,hx,hs⟩ := f.dense_smoothLocus_of_perfectField.inter_open_nonempty
      _ (exclusive_open Z.val) hn
    exact ⟨x,h,by first | exact ⟨hx,hs⟩ | exact ⟨hs,hx⟩⟩
  refine ⟨W,sub,?_,ne,?_,?_⟩
  · intro Z
    rw [← Scheme.Hom.smoothLocus_eq_top_iff]
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro x _
    exact x.property.2.2
  · intro Z Y h
    exact (exclusive_disjoint (Z := Z.val) Y.property (fun e => h (Subtype.ext e.symm))).mono
      (fun _ hx => hx.2.1) (fun _ hy => hy.2.1)
  · apply drop dim (isOpen_iUnion fun Z => (W Z).isOpen)
    intro Z hZ ht
    obtain ⟨x,hx⟩ := (ne ⟨Z,hZ⟩).mpr ht
    exact ⟨x,sub ⟨Z,hZ⟩ hx,Set.mem_iUnion.mpr ⟨⟨Z,hZ⟩,hx⟩⟩

end Q473.CE74.SmoothPieces934A
