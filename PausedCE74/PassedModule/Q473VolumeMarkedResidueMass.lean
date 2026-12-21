import Q473VolumeCenterResidueMass

namespace Q473Plus.Cad
open Module
open scoped Classical

theorem volume_marked_residue_mass {K S C : Type} [Field K] [CharZero K]
    [Fintype S] (marked : Finset C)
    (P : C → Type) [∀ c, Fintype (P c)] (e N : C → ℕ)
    (center : S → Σ c, P c)
    (chart : ∀ c (p : P c), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (L : C → Type) [∀ c, Field (L c)] [∀ c, Algebra K (L c)]
    [∀ c, FiniteDimensional K (L c)]
    (points : ∀ c ∈ marked, P c ≃ (L c →ₐ[K] AlgebraicClosure K))
    (hN : ∀ c ∈ marked, e c ≤ N c)
    (V : C → ℕ → Type) [∀ c j, AddCommGroup (V c j)]
    [∀ c j, Module (L c) (V c j)] [∀ c j, Module K (V c j)]
    [∀ c j, IsScalarTower K (L c) (V c j)]
    (res : ∀ c ∈ marked, ∀ j, j < e c → V c j ≃ₗ[L c] L c) :
    (∑ c ∈ marked, ∑ p : P c, Fintype.card {s // center s = ⟨c,p⟩}) =
      (∑ c ∈ marked, e c * finrank K (L c)) ∧
    (∑ c ∈ marked, ∑ p : P c, Fintype.card {s // center s = ⟨c,p⟩}) =
      ∑ c ∈ marked, ∑ j ∈ Finset.range (min (e c) (N c)), finrank K (V c j) := by
  have branch := fun (c : C) (hc : c ∈ marked) =>
    volume_center_residue_mass (K := K) (L := L c) P e center c (chart c)
      (points c hc) (N c) (hN c hc) (V c) (res c hc)
  constructor
  · exact Finset.sum_congr rfl fun c hc => (branch c hc).1
  · exact Finset.sum_congr rfl fun c hc => (branch c hc).2

end Q473Plus.Cad