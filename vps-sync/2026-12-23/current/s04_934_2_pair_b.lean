import Mathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473.CE74.Spread934

universe u

noncomputable def residualDim {X S : Scheme.{u}} (f : X ⟶ S) (Z : Set X) (s : S) :=
  topologicalKrullDim ↥{x : X | f x = s ∧ x ∈ Z}

/-- Conditional assembly. The two closure tests are the separate constructibility
obligations. Smoothness on the generic fibre is read in the ambient smooth locus
after the generic stalk comparison. -/
theorem common_open {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] {η : S} (hη : Dense ({η} : Set S))
    {I : Type*} [Finite I] (U : I → Opens ↥{x : X | f x = η})
    (smooth : ∀ i, ∀ x ∈ U i, x.val ∈ f.smoothLocus)
    (sep : ∀ i j, i ≠ j → Disjoint (U i : Set ↥{x : X | f x = η}) (U j : Set ↥{x : X | f x = η}))
    (r : WithBot ENat)
    (small : residualDim f {x | ∀ h : f x = η, ∀ i, (⟨x,h⟩ : ↥{x : X | f x = η}) ∉ U i} η < r)
    (openImage : ∀ W : Set X, IsOpen W → η ∉ f '' W → η ∉ closure (f '' W))
    (dimension : ∀ Z : Set X, IsClosed Z → residualDim f Z η < r →
      η ∉ closure {s | ¬ residualDim f Z s < r}) :
    ∃ (V : I → Set X) (B : Set S), IsOpen B ∧ η ∈ B ∧ Dense B ∧
      (∀ i, IsOpen (V i) ∧ V i ⊆ (f.smoothLocus : Set X) ∧
        ∀ x : ↥{x : X | f x = η}, x.val ∈ V i ↔ x ∈ U i) ∧
      (∀ s ∈ B, ∀ x : X, f x = s → ∀ i j, x ∈ V i → x ∈ V j → i = j) ∧
      ∀ s ∈ B, residualDim f (⋃ i, V i)ᶜ s < r := by
  classical
  choose W hw he using fun i => isOpen_induced_iff.mp (U i).isOpen
  let V : I → Set X := fun i => W i ∩ (f.smoothLocus : Set X)
  have ho (i : I) : IsOpen (V i) := (hw i).inter f.smoothLocus.isOpen
  have ht (i : I) (x : ↥{x : X | f x = η}) : x.val ∈ V i ↔ x ∈ U i := by
    have h : x.val ∈ W i ↔ x ∈ U i := Set.ext_iff.mp (he i) x
    exact ⟨fun a => h.mp a.1, fun a => ⟨h.mpr a, smooth i x a⟩⟩
  let D : Set X := {x | ∃ i j, i ≠ j ∧ x ∈ V i ∧ x ∈ V j}
  have od : IsOpen D := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨i,j,n,a,b⟩
    exact ⟨V i ∩ V j, fun y hy => ⟨i,j,n,hy.1,hy.2⟩, (ho i).inter (ho j), a,b⟩
  have hd := openImage D od (by
    rintro ⟨x,⟨i,j,n,a,b⟩,e⟩
    exact Set.disjoint_left.mp (sep i j n) ((ht i ⟨x,e⟩).mp a) ((ht j ⟨x,e⟩).mp b))
  let Z := (⋃ i, V i)ᶜ
  have hz : residualDim f Z η < r := by
    unfold residualDim at small ⊢
    have eq : {x : X | f x = η ∧ x ∈ Z} = {x : X | f x = η ∧ ∀ h : f x = η, ∀ i, (⟨x,h⟩ : ↥{x : X | f x = η}) ∉ U i} := by
      ext x
      simp only [Set.mem_setOf_eq, Z, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact ⟨fun ⟨e,a⟩ => ⟨e,fun h i b => a i ((ht i ⟨x,h⟩).mpr b)⟩,
      fun ⟨e,a⟩ => ⟨e,fun i b => a e i ((ht i ⟨x,e⟩).mp b)⟩⟩
    rw [eq]
    exact small
  have hb := dimension Z (isOpen_iUnion ho).isClosed_compl hz
  refine ⟨V, (closure (f '' D))ᶜ ∩ (closure {s | ¬ residualDim f Z s < r})ᶜ,
    isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl,
    ⟨hd,hb⟩, hη.mono (Set.singleton_subset_iff.mpr ⟨hd,hb⟩),
    fun i => ⟨ho i,fun _ a => a.2,ht i⟩, ?_, ?_⟩
  · intro s hs x e i j a b
    by_contra n
    exact hs.1 (subset_closure ⟨x,⟨i,j,n,a,b⟩,e⟩)
  · intro s hs
    by_contra n
    exact hs.2 (subset_closure n)

end Q473.CE74.Spread934