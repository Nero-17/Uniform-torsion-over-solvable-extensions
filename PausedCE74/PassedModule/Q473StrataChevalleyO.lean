import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Topology

theorem constructiblePieces {X : Type*} [TopologicalSpace X] (S : Set X)
    (h : IsConstructible S) :
    ∃ p : Finset (Set X × Set X),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧ S = ⋃ i ∈ p, i.1 ∩ i.2 := by
  classical
  unfold IsConstructible at h
  induction S, h using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun _ a _ b => ⟨a.1.union b.1, a.2.union b.2⟩,
      fun _ a _ b => ⟨a.1.inter b.1, a.2.inter_isOpen b.2 b.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hu V hv =>
    refine ⟨{(U,Vᶜ)}, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst i
      exact ⟨hu.1,hv.1.isClosed_compl⟩
    · simp [Set.sdiff_eq]
  | sup s _ t _ hs ht =>
    obtain ⟨p,hp,ep⟩ := hs
    obtain ⟨q,hq,eq⟩ := ht
    refine ⟨p ∪ q, fun i hi => (Finset.mem_union.mp hi).elim (hp i) (hq i), ?_⟩
    change s ∪ t = _
    rw [ep,eq]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union]
    grind

theorem chevalleyPieces {X Y : Scheme} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [CompactSpace Y]
    [QuasiSeparatedSpace Y] {s : Set ↥X} (hs : IsConstructible s) :
    ∃ p : Finset (Set ↥Y × Set ↥Y),
      (∀ i ∈ p, IsOpen i.1 ∧ IsClosed i.2) ∧ f '' s = ⋃ i ∈ p, i.1 ∩ i.2 :=
  constructiblePieces _ (f.isConstructible_image hs)

#print axioms chevalleyPieces
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
