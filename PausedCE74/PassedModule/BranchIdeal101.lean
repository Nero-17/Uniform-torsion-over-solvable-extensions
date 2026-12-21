import SearchLift19Wide
namespace Q473Plus.Effect.FiniteProof
open MvPolynomial
variable {σ K : Type} [Field K]

theorem branchIdeal101 (x : σ → K) (S : Set (MvPolynomial σ K))
    (hs : ∀ g ∈ S, eval x g = 0) :
    ∀ g ∈ Ideal.span S, eval x g = 0 := by
  have h : Ideal.span S ≤ RingHom.ker (eval x) := by
    apply Ideal.span_le.mpr
    intro g hg
    exact RingHom.mem_ker.mpr (hs g hg)
  exact fun _ hg => RingHom.mem_ker.mp (h hg)

theorem branchNonzero101 (x : σ → K) (S : Set (MvPolynomial σ K))
    (hs : ∀ g ∈ S, eval x g = 0) (g r b : MvPolynomial σ K)
    (hb : eval x b ≠ 0) (rel : g * r - b ∈ Ideal.span S) :
    eval x g ≠ 0 := by
  have h := branchIdeal101 x S hs _ rel
  rw [map_sub,map_mul,sub_eq_zero] at h
  intro hz
  exact hb (h.symm.trans (by rw [hz,zero_mul]))

#print axioms branchNonzero101
end Q473Plus.Effect.FiniteProof
