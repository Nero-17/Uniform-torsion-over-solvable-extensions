import Mathlib

namespace Q473.CE74.Conjugates991
open Set

variable {X Y B G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [IrreducibleSpace X] [Fintype G]

private theorem common_good (σ : G → X ≃ₜ X) (U : Set X)
    (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ x, ∀ g, σ g x ∈ U := by
  classical
  have aux (s : Finset G) : IsOpen {x | ∀ g ∈ s, σ g x ∈ U} ∧
      {x | ∀ g ∈ s, σ g x ∈ U}.Nonempty := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert g s _ ih =>
      have eq : {x | ∀ i ∈ insert g s, σ i x ∈ U} =
          (σ g ⁻¹' U) ∩ {x | ∀ i ∈ s, σ i x ∈ U} := by
        ext x
        simp
      rw [eq]
      have op := ho.preimage (σ g).continuous
      have ne : (σ g ⁻¹' U).Nonempty := by
        obtain ⟨x, hx⟩ := hn
        exact ⟨(σ g).symm x, by simpa using hx⟩
      exact ⟨op.inter ih.1, nonempty_preirreducible_inter op ih.1 ne ih.2⟩
  obtain ⟨x, hx⟩ := (aux Finset.univ).2
  exact ⟨x, fun g => hx g (Finset.mem_univ g)⟩

theorem descend (D : Set X) (hd : IsOpen D) (f : D → Y)
    (hf : Continuous f) (dom : DenseRange f)
    (E : Set Y) (closedE : IsClosed E) (properE : E ≠ univ)
    (q : X → B) (closedq : IsClosedMap q)
    (σ : G → X ≃ₜ X)
    (orbit : ∀ x y, q y = q x ↔ ∃ g, σ g x = y)
    (points : Set B)
    (lift : ∀ p ∈ points, ∃ x, q x = p ∧ ∀ h : x ∈ D, f ⟨x,h⟩ ∈ E) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U = Subtype.val '' (f ⁻¹' Eᶜ) ∧
      ∃ Z : Set B, IsClosed Z ∧ Z ≠ univ ∧ points ⊆ Z ∧
        q ⁻¹' Z = ⋃ g, σ g ⁻¹' Uᶜ := by
  let U : Set X := Subtype.val '' (f ⁻¹' Eᶜ)
  have ho : IsOpen U := hd.isOpenMap_subtype_val _ (closedE.isOpen_compl.preimage hf)
  have hn : U.Nonempty := by
    by_contra he
    apply properE
    apply eq_univ_of_forall
    intro y
    apply (closure_minimal _ closedE) (dom y)
    rintro _ ⟨x, rfl⟩
    by_contra hx
    exact he ⟨x.val, x, hx, rfl⟩
  refine ⟨U, ho, hn, rfl, q '' Uᶜ, closedq _ ho.isClosed_compl, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := common_good σ U ho hn
    intro he
    obtain ⟨y, hy, heq⟩ := (show q x ∈ q '' Uᶜ by rw [he]; trivial)
    obtain ⟨g, rfl⟩ := (orbit x y).mp heq
    exact hy (hx g)
  · intro p hp
    obtain ⟨x, rfl, hx⟩ := lift p hp
    refine ⟨x, ?_, rfl⟩
    rintro ⟨⟨y, hy⟩, he, rfl⟩
    exact he (hx hy)
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨g, rfl⟩ := (orbit x y).mp he
      exact ⟨g, hy⟩
    · rintro ⟨g, hg⟩
      exact ⟨σ g x, hg, (orbit x _).mpr ⟨g, rfl⟩⟩

end Q473.CE74.Conjugates991
