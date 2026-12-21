import CadEvaluationResidue1113

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

/-- Use the residue-field calculation for the affine charts of the quotient
with arbitrary level-three markings. No fixed Weil form is required. -/
theorem frameDegreeUnion2970 {g d : ℕ} {A Γ : Type*} [CommRing A] [Algebra ℚ A]
    [Group Γ] (Y : ∀ i : Member g d, Set (A →ₐ[ℚ] i.K))
    (image : ∀ i : Member g d, (A →ₐ[ℚ] i.K) → Subgroup Γ)
    (layers : ∀ m n : ℕ, 0 < m → 0 < n → m * n ≤ d →
      ∃ R : Set (Subgroup Γ), R.Finite ∧
        ∀ (i : Member g d) (v : A →ₐ[ℚ] i.K), v ∈ Y i →
          Module.finrank ℚ (evaluationResidue1113 v) = m →
          Module.finrank (evaluationResidue1113 v) i.K = n →
          ∃ H ∈ R, ∃ a : Γ, image i v = H.map (MulAut.conj a).toMonoidHom) :
    ∃ R : Set (Subgroup Γ), R.Finite ∧
      ∀ (i : Member g d) (v : A →ₐ[ℚ] i.K), v ∈ Y i →
        ∃ H ∈ R, ∃ a : Γ, image i v = H.map (MulAut.conj a).toMonoidHom := by
  classical
  let D := {p : Fin (d + 1) × Fin (d + 1) //
    0 < p.1.val ∧ 0 < p.2.val ∧ p.1.val * p.2.val ≤ d}
  have step (p : D) := layers p.val.1.val p.val.2.val p.property.1
    p.property.2.1 p.property.2.2
  choose R fin cover using step
  refine ⟨⋃ p : D, R p, Set.finite_iUnion fin, ?_⟩
  intro i v hv
  obtain ⟨_, _, tower, hm, hn⟩ := evaluation_member_degree1113 i v
  let p : D := ⟨(⟨_, Nat.lt_succ_of_le hm⟩, ⟨_, Nat.lt_succ_of_le hn⟩),
    Module.finrank_pos, Module.finrank_pos, tower.le.trans i.degree⟩
  obtain ⟨H, hH, a, ha⟩ := cover p i v hv rfl rfl
  exact ⟨H, Set.mem_iUnion.mpr ⟨p, hH⟩, a, ha⟩

end Q473Plus.Cad
