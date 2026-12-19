import Q473.Division.CanonicalCyclotomic
import Q473.Division.Tower

namespace Q473.Division

variable {K : Type} [Field K] {G : Type*} [Group G] {T : ℕ → Type*}

/-- At some torsion level the pairing attains every p-th root of unity.
The homomorphism to the absolute Galois group allows restriction to a subgroup. -/
def HasPrimeEquivariantPairing (f : G →* Field.absoluteGaloisGroup K)
    (ρ : ∀ n, G →* Equiv.Perm (T n)) (p : ℕ) : Prop :=
  ∃ (m : ℕ) (e : T m → T m → AlgebraicClosure K),
    (∀ ζ : AlgebraicClosure K, ζ ^ p = 1 → ∃ x y, e x y = ζ) ∧
    ∀ g x y, e (ρ m g x) (ρ m g y) =
      (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from f g) (e x y)

variable {f : G →* Field.absoluteGaloisGroup K}
  {ρ : ∀ n, G →* Equiv.Perm (T n)} {p : ℕ}

theorem HasPrimeEquivariantPairing.fixes
    (h : HasPrimeEquivariantPairing f ρ p) {g : G} (hg : g ∈ divisionKernel ρ)
    (ζ : AlgebraicClosure K) (hζ : ζ ^ p = 1) :
    (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from f g) ζ = ζ := by
  obtain ⟨m, e, hsurj, hequiv⟩ := h
  obtain ⟨x, y, rfl⟩ := hsurj ζ hζ
  unfold divisionKernel at hg
  have hfix : ρ m g = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hg m)
  rw [← hequiv, hfix]
  rfl

variable [NumberField K] [Fact p.Prime]

theorem HasPrimeEquivariantPairing.ker_le
    (h : HasPrimeEquivariantPairing f ρ p) :
    divisionKernel ρ ≤ ((primeCyclotomic K p).comp f).ker := by
  intro g hg
  change f g ∈ (primeCyclotomic K p).ker
  exact (mem_ker_primeCyclotomic_iff K p (f g)).mpr (h.fixes hg)

theorem HasPrimeEquivariantPairing.ker_le_id
    {σ : ∀ n, Field.absoluteGaloisGroup K →* Equiv.Perm (T n)}
    (h : HasPrimeEquivariantPairing (MonoidHom.id (Field.absoluteGaloisGroup K)) σ p) :
    divisionKernel σ ≤ (primeCyclotomic K p).ker :=
  h.ker_le

end Q473.Division
