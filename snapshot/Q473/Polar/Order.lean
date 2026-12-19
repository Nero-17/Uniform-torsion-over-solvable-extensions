import Mathlib

/-!
# Overlattices of bounded index

For a fixed additive lattice `L`, the subgroup `n • M` modulo `n • L`
determines any overlattice `M` with `n • M ≤ L`.  The argument works
in an arbitrary torsion-free abelian group, without choosing a basis.
-/

namespace Q473.Polar

variable {V : Type*} [AddCommGroup V]

/-- A positive relative index bounded by `N` gives a common denominator.
Mathlib's relative index is zero for an infinite quotient. -/
theorem factorial_nsmul_mem_of_relIndex_le {L M : AddSubgroup V} {N : ℕ}
    (hpos : 0 < L.relIndex M) (hle : L.relIndex M ≤ N) {x : V} (hx : x ∈ M) :
    N.factorial • x ∈ L := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hpos hle
  rw [hk, Nat.mul_comm, mul_smul]
  exact L.nsmul_mem (L.nsmul_relIndex_mem hx) k

variable [HasUniqueDiv V]

/-- Overlattices with a fixed nonzero denominator are determined by
subsets of the finite quotient of the original lattice by its multiples. -/
theorem finite_overlattices_of_nsmul (L : AddSubgroup V) [AddGroup.FG L]
    {n : ℕ} (hn : n ≠ 0) :
    {M : AddSubgroup V | L ≤ M ∧ ∀ x ∈ M, n • x ∈ L}.Finite := by
  let multiples := (nsmulAddMonoidHom (α := L) n).range
  haveI : Finite (L ⧸ multiples) :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mp
      (AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg L hn)
  let residues (M : AddSubgroup V) : Set (L ⧸ multiples) :=
    {q | ∃ y : L, (y : L ⧸ multiples) = q ∧ ∃ z ∈ M, n • z = (y : V)}
  have recover {M P : AddSubgroup V} (hP : L ≤ P)
      (hM : ∀ x ∈ M, n • x ∈ L) (he : residues M = residues P) : M ≤ P := by
    intro x hx
    let a : L := ⟨n • x, hM x hx⟩
    have ha : (a : L ⧸ multiples) ∈ residues M := ⟨a, rfl, x, hx, rfl⟩
    rw [he] at ha
    obtain ⟨y, hy, z, hz, hzy⟩ := ha
    have hmem : a - y ∈ multiples := QuotientAddGroup.eq_iff_sub_mem.mp hy.symm
    obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp hmem
    have hsub : n • (w : V) = n • x - (y : V) := congrArg Subtype.val hw
    rw [← hzy, ← smul_sub] at hsub
    have hdiff : x - z ∈ P := (nsmul_right_injective hn hsub) ▸ hP w.property
    exact sub_add_cancel x z ▸ P.add_mem hdiff hz
  refine Set.Finite.of_finite_image (f := residues) (Set.toFinite _) ?_
  intro M hM P hP he
  exact le_antisymm (recover hP.1 hM.2 he) (recover hM.1 hP.2 he.symm)

/-- For each fixed lattice there are finitely many overlattices of index
at most `N`, regardless of which multiplication table is imposed. -/
theorem finite_overlattices_of_relIndex_le (L : AddSubgroup V) [AddGroup.FG L] (N : ℕ) :
    {M : AddSubgroup V | L ≤ M ∧ 0 < L.relIndex M ∧ L.relIndex M ≤ N}.Finite := by
  apply (finite_overlattices_of_nsmul L N.factorial_ne_zero).subset
  intro M hM
  exact ⟨hM.1, fun _ hx => factorial_nsmul_mem_of_relIndex_le hM.2.1 hM.2.2 hx⟩

end Q473.Polar
