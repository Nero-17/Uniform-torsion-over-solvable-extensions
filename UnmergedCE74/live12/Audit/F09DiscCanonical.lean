import Q473VolumeDiscJoined
import Q473VolumeLocalLength
open Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
theorem f09_disc_canonical {K : Type*} [Field K] {P C : Type} [Group P] [Fintype C]
    (t : P) (ε length : ℚ) (short : ε * length < 1)
    (ray : C → Ray) (e deg : C → ℕ)
    (hl : ∀ c, (ray c).length = length) (he : ∀ c, (ray c).e = e c)
    (hf : ∀ c, (ray c).finiteRay ↔ orderOf t ≠ 0)
    (ho : ∀ c, (ray c).finiteRay → (ray c).order = orderOf t)
    (R : ↥(Finset.univ.filter fun c : C => (ray c).marked ε) → Type*) [∀ c, CommRing (R c)] [∀ c, IsDomain (R c)]
    [∀ c, Algebra K (R c)] (z : ∀ c, R c) (hz : ∀ c, z c ≠ 0)
    [∀ c, ∀ j : ℕ, FiniteDimensional K (R c ⧸ (Ideal.span {z c} : Ideal (R c)) ^ j)]
    (degree : ∀ c, finrank K (R c ⧸ (Ideal.span {z c} : Ideal (R c))) = deg c.val)
    {F : Type*} [AddCommGroup F] [Module K F]
    (res : ∀ c : ↥(Finset.univ.filter fun c : C => (ray c).marked ε), F →ₗ[K] (R c ⧸ (Ideal.span {z c} : Ideal (R c)) ^ e c.val))
    (extend : ∀ c : ↥(Finset.univ.filter fun c : C => (ray c).marked ε), (R c ⧸ (Ideal.span {z c} : Ideal (R c)) ^ e c.val) →ₗ[K] F)
    (locality : ∀ x : F, (∀ c, res c x = 0) → x = 0)
    (same : ∀ c x, res c (extend c x) = x)
    (disjoint : ∀ c b, c ≠ b → ∀ x, res c (extend b x) = 0)
    (r : ℕ) (p q : Polynomial ℝ)
    (lower : (p - Polynomial.C (finrank K F : ℝ) * q).degree < (r : WithBot ℕ)) :
    finrank K F = (∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c) ∧
    (p - Polynomial.C
      ((∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c : ℕ) : ℝ) *
        q).degree < (r : WithBot ℕ) := by
  let marked : Finset C := Finset.univ.filter fun c => (ray c).marked ε
  have identify : ∀ c, c ∈ marked ↔ (ray c).marked ε := by intro c; simp [marked]

  have factors := volume_clopen_factors
    (V := fun c : ↥marked => R c ⧸ (Ideal.span {z c} : Ideal (R c)) ^ e c.val)
    res extend locality same disjoint
  have h : finrank K F = ∑ c ∈ marked, e c * deg c := by
    rw [volume_marked_local_length K marked e R z hz factors]
    calc
      _ = ∑ c : ↥marked, e c.val * deg c.val :=
        Finset.sum_congr rfl fun c _ => congrArg (e c.val * ·) (degree c)
      _ = _ := Finset.sum_attach marked (fun c => e c * deg c)
  have eq : marked = discMarked t ((ε * length : ℚ) : ℝ) e := by
    rw [← short_branch_marking t ε length short ray e hl he hf ho]
    ext c
    simp only [identify c, Finset.mem_filter, Finset.mem_univ, true_and]
  have mass : finrank K F = ∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e,
      e c * deg c := by
    rw [← eq]
    exact h
  exact ⟨mass, by rw [← mass]; exact lower⟩

#print axioms f09_disc_canonical
end Q473Plus.Cad
