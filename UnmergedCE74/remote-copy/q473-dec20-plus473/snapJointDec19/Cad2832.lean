import TowerCad20Arithmetic

namespace Q473Plus.Cad

private theorem cad2832_basis_from_generators
    {k F ι : Type} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (x : ι → F)
    (gen : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F)
    (dim : Algebra.trdeg k F = n) :
    ∃ indices : Fin n → ι, IsTranscendenceBasis k (fun j => x (indices j)) := by
  classical
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := gen
  obtain ⟨t, sub, basis⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
  have card : Cardinal.mk (Fin n) = Cardinal.mk t := by
    rw [basis.cardinalMk_eq_trdeg, dim]
    simp
  obtain ⟨e⟩ := Cardinal.eq.mp card
  have mem : ∀ j : Fin n, ∃ i, x i = (e j).val := fun j => sub (e j).property
  choose indices hi using mem
  refine ⟨indices, ?_⟩
  change IsTranscendenceBasis k (fun j => x (indices j))
  simp_rw [hi]
  exact (isTranscendenceBasis_equiv e).mpr basis

theorem cad_general_of_pluricanonical_image
    {k F ι J : Type} [Field k] [Field F] [Algebra k F] [Finite ι]
    {n m : ℕ} (x : ι → F) (hx : x ≠ 0)
    (v : CadForm k F n m) (hv : v ≠ 0)
    (c : J → F) (a : J) (ha : c a ≠ 0)
    (gen : Algebra.IsAlgebraic
      (Algebra.adjoin k (Set.range (fun j => c j / c a))) F)
    (dim : Algebra.trdeg k F = n)
    (hs : ∀ b, x b ≠ 0 → ∀ j,
      c j • v ∈ Submodule.span (cadAffineRing k x b)
        (Set.range (cadLocalTensor k (cadAffineRing k x b) n m))) :
    cadGeneralType k F n := by
  obtain ⟨indices, basis⟩ := cad2832_basis_from_generators
    (fun j => c j / c a) gen dim
  let pick : Fin (n+1) → J := Fin.cases a indices
  refine cad_general_type_of_spans x hx _ basis v hv (fun j => c (pick j))
    ?_ ?_ (fun b hb j => hs b hb (pick j))
  · simpa [pick] using ha
  · simpa [pick] using basis.1

end Q473Plus.Cad
