import Mathlib

namespace Q473Plus.Cad

/-- The exceptional locus is split into finitely many smaller pieces.
Each new piece uses its own ambient image and its own index bound. -/
theorem finite_specialisations_by_dimension {P X G : Type*}
    (dim : P → ℕ) (points : P → Set X) (specialise : X → G)
    (index : P → G → ℕ) (isOpenIn : P → G → Prop)
    (small : ∀ p n, {g | isOpenIn p g ∧ index p g ≤ n}.Finite)
    (step : ∀ p, ∃ (n : ℕ) (children : Set P), children.Finite ∧
      (∀ q ∈ children, dim q < dim p) ∧
      ∀ x ∈ points p, (isOpenIn p (specialise x) ∧ index p (specialise x) ≤ n) ∨
        ∃ q ∈ children, x ∈ points q)
    (root : P) :
    ∃ pieces : Set (P × ℕ), pieces.Finite ∧
      (∀ x ∈ points root, ∃ t ∈ pieces, x ∈ points t.1 ∧
        isOpenIn t.1 (specialise x) ∧ index t.1 (specialise x) ≤ t.2) ∧
      (specialise '' points root).Finite := by
  classical
  induction root using (measure dim).wf.induction with
  | h p ih =>
    obtain ⟨n, c, hc, hd, hs⟩ := step p
    choose f hf using fun q : c => ih q.val (hd q.val q.property)
    letI : Fintype c := hc.fintype
    have hfin : (⋃ q : c, f q).Finite :=
      Set.finite_iUnion (fun q => (hf q).1)
    refine ⟨insert (p,n) (⋃ q : c, f q), hfin.insert _, ?_, ?_⟩
    · intro x hx
      rcases hs x hx with h | ⟨q,hq,hxq⟩
      · exact ⟨(p,n), Set.mem_insert _ _, hx, h⟩
      · obtain ⟨t, ht, ht'⟩ := (hf ⟨q,hq⟩).2.1 x hxq
        exact ⟨t, Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨q,hq⟩,ht⟩), ht'⟩
    · have hsub : (⋃ q : c, specialise '' points q.val).Finite :=
        Set.finite_iUnion (fun q => (hf q).2.2)
      apply ((small p n).union hsub).subset
      rintro _ ⟨x,hx,rfl⟩
      rcases hs x hx with h | ⟨q,hq,hxq⟩
      · exact Or.inl h
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨q,hq⟩,x,hxq,rfl⟩)

end Q473Plus.Cad
