import Q473.CountBridge.DominantPieces

/-! # A pointwise geometric criterion for splitting -/

open AlgebraicGeometry

namespace Q473.CountBridge

universe u

variable {k : Type u} [Field k]

/-- The point can be nonclosed. Each witness concerns a single point
and the two locally closed images of the proposed piece. -/
def PointPieceInput (k : Type u) [Field k] : Prop :=
  ∀ (P : Problem k), LocallyOfFiniteType P.β → QuasiCompact P.β →
    LocallyOfFiniteType P.x → QuasiCompact P.x →
    (IsOpen P.parameters ∨ IsClosed P.parameters) → IsClosed P.locus →
    ∀ η ∈ P.locus, P.x η ∈ P.parameters →
      ∃ Q : RankFreePiece P, η ∈ Set.range Q.j ∧
        (∃ W D : Set P.X, IsOpen W ∧ IsClosed D ∧ Set.range Q.j = W ∩ D) ∧
        ∃ U F : Set P.B, IsOpen U ∧ IsClosed F ∧ Set.range Q.a = U ∩ F

/-- The generic point of the image closure lies in the parameter locus.
In the closed case use density, and in the open case use nonemptiness. -/
theorem PointPieceInput.dominant (input : PointPieceInput k) : DominantPieceInput k := by
  intro P hβ hβq hx hxq hp hl C hc hir hs hdense
  have hη := hir.isGenericPoint_genericPoint hc
  have hbase : IsGenericPoint (P.x hir.genericPoint) (closure (P.x '' C)) :=
    hη.image P.x.continuous
  have hparam : P.x hir.genericPoint ∈ P.parameters := by
    rcases hp with ho | hclosed
    · have hn : ((P.x '' C) ∩ P.parameters).Nonempty := by
        by_contra h
        have hempty := Set.not_nonempty_iff_eq_empty.mp h
        have hmem := hdense hbase.mem
        rw [hempty, closure_empty] at hmem
        exact hmem
      obtain ⟨t, ht, htp⟩ := hn
      exact (hbase.mem_open_set_iff ho).mpr ⟨t, subset_closure ht, htp⟩
    · exact closure_minimal Set.inter_subset_right hclosed (hdense hbase.mem)
  obtain ⟨Q, hQ, ⟨W, D, hw, hD, he⟩, hloc⟩ :=
    input P hβ hβq hx hxq hp hl hir.genericPoint (hs hη.mem) hparam
  rw [he] at hQ
  have hsub : C ⊆ D := (hη.mem_closed_set_iff hD).mp hQ.2
  refine ⟨W, hw, ⟨hir.genericPoint, hη.mem, hQ.1⟩, Q, ?_, hloc⟩
  rw [he]
  exact fun _ h => ⟨h.2, hsub h.1⟩

theorem PointPieceInput.splitting (input : PointPieceInput k) : GeometricSplitting k :=
  input.dominant.splitting

end Q473.CountBridge
