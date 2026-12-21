import Q473VolumeGroupedCycles
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

open Fin.CommRing in
theorem volume_grouped_generic_rank {J P : Type} [Group P]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i c, NeZero (e n i c)]
    (O' : ∀ n i, C n i → Type) [∀ n i c, Fintype (O' n i c)]
    (count : ∀ n i c, Fintype.card (O' n i c) = deg n i c)
    (cycles : ∀ n i, (Σ c, O' n i c × Fin (e n i c)) ≃ D n)
    (advance : ∀ n i c a j, σ n i (cycles n i ⟨c,a,j⟩) = cycles n i ⟨c,a,j+1⟩) 
    (L : J → Type) [∀ i, Field (L i)]
    (F : ℕ → J → Type) [∀ n i, AddCommGroup (F n i)] [∀ n i, Module (L i) (F n i)]
    (O : ∀ n i, ↥(discMarked (ρ i) (eps i) (e n i)) → Type)
    [∀ n i c, CommRing (O n i c)] [∀ n i c, IsDomain (O n i c)]
    [∀ n i c, Algebra (L i) (O n i c)]
    (z : ∀ n i c, O n i c) (hz : ∀ n i c, z n i c ≠ 0)
    [∀ n i c, ∀ j : ℕ, FiniteDimensional (L i)
      (O n i c ⧸ (Ideal.span {z n i c} : Ideal (O n i c)) ^ j)]
    (resdeg : ∀ n i c, finrank (L i)
      (O n i c ⧸ (Ideal.span {z n i c} : Ideal (O n i c))) = deg n i c.val)
    (res : ∀ n i c, F n i →ₗ[L i]
      (O n i c ⧸ (Ideal.span {z n i c} : Ideal (O n i c)) ^ e n i c.val))
    (ext : ∀ n i c, (O n i c ⧸ (Ideal.span {z n i c} : Ideal (O n i c)) ^ e n i c.val)
      →ₗ[L i] F n i)
    (locality : ∀ n i x, (∀ c, res n i c x = 0) → x = 0)
    (same : ∀ n i c y, res n i c (ext n i c y) = y)
    (disjoint : ∀ n i c a, c ≠ a → ∀ y, res n i c (ext n i a y) = 0) :
    (∀ n i, finrank (L i) (F n i) = (Finset.univ.filter (fun d : D n =>
      ((cycles n i).symm d).1 ∈ discMarked (ρ i) (eps i) (e n i))).card) ∧
    (∀ i, Tendsto (fun n => (finrank (L i) (F n i) : ℝ) / Fintype.card (D n))
      atTop (𝓝 0)) ∧
    (∀ n i, Fintype.card (D n) = ∑ c, e n i c * deg n i c) := by
  have rank_eq : ∀ n i, finrank (L i) (F n i) =
      ∑ c ∈ discMarked (ρ i) (eps i) (e n i), e n i c * deg n i c := by
    intro n i
    let marked := discMarked (ρ i) (eps i) (e n i)
    have factors := volume_clopen_factors (K := L i)
      (V := fun c : ↥marked =>
        O n i c ⧸ (Ideal.span {z n i c} : Ideal (O n i c)) ^ e n i c.val)
      (res n i) (ext n i) (locality n i) (same n i) (disjoint n i)
    rw [volume_marked_local_length (L i) marked (e n i) (O n i) (z n i) (hz n i) factors]
    calc
      _ = ∑ c : ↥marked, e n i c.val * deg n i c.val :=
        Finset.sum_congr rfl fun c _ => congrArg (e n i c.val * ·) (resdeg n i c)
      _ = _ := Finset.sum_attach marked (fun c => e n i c * deg n i c)

  have h := volume_grouped_cycle_mass (C := C) ρ eps pos σ null e deg O' count cycles advance
  refine ⟨fun n i => (rank_eq n i).trans (h.1 n i).symm, ?_, h.2.2⟩
  intro i
  simp only [rank_eq]
  exact h.2.1 i

end Q473Plus.Cad
