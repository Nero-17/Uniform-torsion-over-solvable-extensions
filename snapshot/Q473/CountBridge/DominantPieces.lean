import Q473.CountBridge.GenericPieces
import Q473.CountBridge.RankFreePiece

/-! # One generic piece on a closed irreducible source -/

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

universe u
variable {k : Type u} [Field k]

/-- The source is irreducible and the selected parameters are dense in
its image closure. The base of the piece need only have locally closed
image. No base stratum or dimension bound occurs in this input. -/
def DominantPieceInput (k : Type u) [Field k] : Prop :=
  ∀ (P : Problem k), LocallyOfFiniteType P.β → QuasiCompact P.β →
    LocallyOfFiniteType P.x → QuasiCompact P.x →
    (IsOpen P.parameters ∨ IsClosed P.parameters) → IsClosed P.locus →
    ∀ C : Set P.X, IsClosed C → IsIrreducible C → C ⊆ P.locus →
      closure (P.x '' C) ⊆ closure ((P.x '' C) ∩ P.parameters) →
      ∃ W : Set P.X, IsOpen W ∧ (C ∩ W).Nonempty ∧
      ∃ Q : RankFreePiece P, C ∩ W ⊆ Set.range Q.j ∧
        ∃ U F : Set P.B, IsOpen U ∧ IsClosed F ∧ Set.range Q.a = U ∩ F

/-- Density of the graph over the selected base forces density of its image. -/
theorem MeetsEveryOpen.image_dense {P : Problem k} {Z : Set P.parameters} {C : Set P.X}
    (h : MeetsEveryOpen P Z C) (hz : Z.Nonempty) :
    closure (P.x '' C) ⊆ closure ((P.x '' C) ∩ P.parameters) := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closure_iff]
  intro V hv hxv
  obtain ⟨t, _, y, ⟨hy, hyv⟩, he⟩ := h Set.univ isOpen_univ (by simpa using hz)
    (P.x ⁻¹' V) (hv.preimage P.x.continuous) ⟨x, hx, hxv⟩
  have hp : P.x y ∈ P.parameters := he.symm ▸ t.property
  exact ⟨P.x y, hyv, ⟨y, hy, rfl⟩, hp⟩

/-- A closed set containing the image of an open part of the source
contains the full selected base. Intersecting with the open factor of
the locally closed base image now gives the common parameter open. -/
theorem DominantPieceInput.generic (input : DominantPieceInput k) : GenericPieceInput k := by
  intro P hβ hβq hx hxq hp hl r d hr Z _ hi C hc hir hs h
  obtain ⟨W, hw, hn, Q, hj, U, F, hu, hf, he⟩ :=
    input P hβ hβq hx hxq hp hl C hc hir hs (h.image_dense hi.1)
  have image (x : P.X) (hxc : x ∈ C ∩ W) : P.x x ∈ U ∩ F := by
    rw [← he]
    obtain ⟨y, rfl⟩ := hj hxc
    refine ⟨Q.π (Q.x y), ?_⟩
    exact (congrArg (fun f : Q.X ⟶ P.B => f y) Q.liftsOver).symm
  have hF (t : P.parameters) (ht : t ∈ Z) : t.val ∈ F := by
    by_contra hnot
    obtain ⟨s, ⟨_, hsf⟩, x, hxc, heq⟩ := h (Subtype.val ⁻¹' Fᶜ)
      (hf.isOpen_compl.preimage continuous_subtype_val) ⟨t, ht, hnot⟩ W hw hn
    have hmem : s.val ∈ F := by rw [← heq]; exact (image x hxc).2
    exact hsf hmem
  obtain ⟨t, ⟨ht, _⟩, x, hxc, hxt⟩ := h Set.univ isOpen_univ
    (by simpa using hi.1) W hw hn
  have htU : t.val ∈ U := by rw [← hxt]; exact (image x hxc).1
  refine ⟨Subtype.val ⁻¹' U, hu.preimage continuous_subtype_val, ⟨t, ht, htU⟩,
    W, hw, hn, Q.toPiece hr, ?_, ?_⟩
  · intro s hsz
    change s.val ∈ Set.range Q.a
    rw [he]
    exact ⟨hsz.2, hF s hsz.1⟩
  · exact fun _ _ _ hmem _ => hj hmem

theorem DominantPieceInput.splitting (input : DominantPieceInput k) : GeometricSplitting k :=
  input.generic.splitting

end Q473.CountBridge
