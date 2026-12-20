import Q473VolumeFactorialLoss
import Q473VolumeDiscSplit
import Q473VolumeLocalLength
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
theorem volume_disc_factorial_loss {J : Type} [Fintype J]
    {P : Type} [Group P] (ρ : J → P) (eps : J → ℝ)
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ)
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
    (disjoint : ∀ n i c a, c ≠ a → ∀ y, res n i c (ext n i a y) = 0)
    (r : ℕ) (boundary : J → Polynomial ℝ) (intersection : J → ℝ)
    (lead : ∀ i, (r.factorial : ℝ) * (boundary i).coeff r = intersection i)
    (error : ℕ → J → Polynomial ℝ)
    (small : ∀ n i, (error n i).degree < (r : WithBot ℕ))
    (d : ℕ → ℕ)
    (mass : ∀ i, Tendsto (fun n =>
      ((∑ c ∈ discMarked (ρ i) (eps i) (e n i), e n i c * deg n i c : ℕ) : ℝ) /
        d n) atTop (𝓝 0)) :
    let p := fun n i => Polynomial.C (finrank (L i) (F n i) : ℝ) * boundary i + error n i
    (∀ n, (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) =
      (r + 1 : ℝ) * ∑ i, intersection i *
        ((∑ c ∈ discMarked (ρ i) (eps i) (e n i), e n i c * deg n i c : ℕ) : ℝ)) ∧
    Tendsto (fun n => (∑ i, ((r+1).factorial : ℝ) * (p n i).coeff r) / d n)
      atTop (𝓝 0) := by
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

  simp only [rank_eq]
  exact volume_boundary_factorial_loss r boundary intersection lead
    (fun n i => ∑ c ∈ discMarked (ρ i) (eps i) (e n i), e n i c * deg n i c)
    error small d mass

#print axioms volume_disc_factorial_loss
end Q473Plus.Cad
