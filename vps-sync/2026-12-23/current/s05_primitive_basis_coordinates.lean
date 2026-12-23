import s05_primitive_conditional
import s05_primitive_quot_basis

namespace Q473.CE74.Primitive1349
noncomputable section

variable {E : Type} [AddCommGroup E] {r : ℕ}
variable (B : Module.Basis (Fin r) ℤ E)

def rationalCoordinates : E →ₗ[ℤ] (Fin r → ℚ) where
  toFun x j := (B.repr x j : ℚ)
  map_add' x y := by
    funext j
    simp
  map_smul' m x := by
    funext j
    change (B.repr (m • x) j : ℚ) = m • (B.repr x j : ℚ)
    rw [map_smul, Finsupp.smul_apply]
    simp [zsmul_eq_mul]

theorem rationalCoordinates_apply (x : E) (j : Fin r) :
    rationalCoordinates B x j = (B.repr x j : ℚ) := rfl

theorem rationalCoordinates_span :
    Submodule.span ℚ (Set.range (rationalCoordinates B)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℚ (Fin r)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨B j, ?_⟩
  funext k
  by_cases h : j = k
  · subst k
    simp [rationalCoordinates_apply]
  · simp [rationalCoordinates_apply, Ne.symm h]

theorem primitive_basis_coordinates (S : Submodule ℚ (Fin r → ℚ))
    (i : ℕ) (hd : Module.finrank ℚ S = i) (_hi : 1 ≤ i) (hir : i < r) :
    let ι := rationalCoordinates B
    let O := (S.restrictScalars ℤ).comap ι
    (∀ x j, ι x j = (B.repr x j : ℚ)) ∧
    Submodule.span ℚ (Set.range ι) = ⊤ ∧
    Function.Surjective O.mkQ ∧
    (∀ x, O.mkQ x = 0 ↔ ι x ∈ S) ∧
    (∀ m : ℤ, m ≠ 0 → ∀ x : E, m • x ∈ O → x ∈ O) ∧
    (∀ m : ℤ, m ≠ 0 → ∀ y : E ⧸ O, m • y = 0 → y = 0) ∧
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℤ (E ⧸ O)) (j : Fin n) (z : E),
      O.mkQ z = b j ∧ b.repr (O.mkQ z) j = 1 := by
  let ι := rationalCoordinates B
  let O := (S.restrictScalars ℤ).comap ι
  have hker : ∀ x, O.mkQ x = 0 ↔ ι x ∈ S := by
    intro x
    change (Submodule.Quotient.mk x : E ⧸ O) = 0 ↔ x ∈ O
    exact Submodule.Quotient.mk_eq_zero O
  have hsmall : Module.finrank ℚ S < Module.finrank ℚ (Fin r → ℚ) := by
    simpa [hd] using hir
  haveI : Module.Finite ℤ E := Module.Finite.of_basis B
  obtain ⟨n, ⟨b⟩⟩ := quotient_basis ι S
  obtain ⟨sat, torsion, ⟨j⟩, lift⟩ :=
    primitive ι.toAddMonoidHom (rationalCoordinates_span B) S hsmall
      O.mkQ.toAddMonoidHom O.mkQ_surjective hker b
  obtain ⟨z, hz, hcoord⟩ := lift j
  exact ⟨rationalCoordinates_apply B, rationalCoordinates_span B, O.mkQ_surjective,
    hker, sat, torsion, n, b, j, z, hz, hcoord⟩

end
end Q473.CE74.Primitive1349
