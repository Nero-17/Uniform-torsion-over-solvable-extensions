import Mathlib

/-! Splitting the saturated short lattice in Q473, §3.2. -/

namespace Q473.Polar

variable {E : Type*} [AddCommGroup E]

/-- Saturation in the integral lattice kills the torsion of the quotient. -/
theorem quotient_torsionFree_of_saturated (O : Submodule ℤ E)
    (hsat : ∀ a : ℤ, a ≠ 0 → ∀ x : E, a • x ∈ O → x ∈ O) :
    Module.IsTorsionFree ℤ (E ⧸ O) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a y h
  obtain ⟨x, rfl⟩ := O.mkQ_surjective y
  by_cases ha : a = 0
  · exact Or.inl ha
  apply Or.inr
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hsat a ha x h

/-- The retraction and primitive coordinate can be chosen using the same
section of the free quotient. In particular the chosen lift is killed by
the retraction. -/
theorem splitting_of_torsionFree_quotient [Module.Finite ℤ E]
    (O : Submodule ℤ E) (hO : O ≠ ⊤) [Module.IsTorsionFree ℤ (E ⧸ O)] :
    ∃ (π : E →+ O) (φ : E →+ ℤ) (z : E),
      (∀ x : O, π (x : E) = x) ∧ (∀ x : O, φ (x : E) = 0) ∧
        φ z = 1 ∧ π z = 0 := by
  have hq (x : E) : O.mkQ x = 0 ↔ x ∈ O := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨x, hx⟩ : ∃ x : E, x ∉ O := by
    by_contra! hall
    exact hO (eq_top_iff.mpr fun y _ => hall y)
  letI : Nontrivial (E ⧸ O) := ⟨⟨O.mkQ x, 0, fun h => hx ((hq x).mp h)⟩⟩
  letI : Module.Free ℤ (E ⧸ O) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property O.mkQ LinearMap.id O.mkQ_surjective
  have hsec (y : E ⧸ O) : O.mkQ (s y) = y := DFunLike.congr_fun hs y
  let π : E →ₗ[ℤ] O := LinearMap.codRestrict O (LinearMap.id - s.comp O.mkQ) (by
    intro y
    change y - s (O.mkQ y) ∈ O
    rw [← hq, map_sub, hsec, sub_self])
  let b := Module.Free.chooseBasis ℤ (E ⧸ O)
  obtain ⟨i⟩ := b.index_nonempty
  refine ⟨π.toAddMonoidHom, ((b.coord i).comp O.mkQ).toAddMonoidHom, s (b i), ?_, ?_, ?_, ?_⟩
  · intro y
    apply Subtype.ext
    change (y : E) - s (O.mkQ y) = (y : E)
    rw [(hq y).mpr y.property, map_zero, sub_zero]
  · intro y
    change b.coord i (O.mkQ y) = 0
    rw [(hq y).mpr y.property, map_zero]
  · change b.coord i (O.mkQ (s (b i))) = 1
    rw [hsec, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]
  · apply Subtype.ext
    change s (b i) - s (O.mkQ (s (b i))) = 0
    rw [hsec, sub_self]

/-- Integral projection data for a proper saturated submodule. -/
theorem splitting_of_saturated [Module.Finite ℤ E] (O : Submodule ℤ E) (hO : O ≠ ⊤)
    (hsat : ∀ a : ℤ, a ≠ 0 → ∀ x : E, a • x ∈ O → x ∈ O) :
    ∃ (π : E →+ O) (φ : E →+ ℤ) (z : E),
      (∀ x : O, π (x : E) = x) ∧ (∀ x : O, φ (x : E) = 0) ∧
        φ z = 1 ∧ π z = 0 := by
  letI := quotient_torsionFree_of_saturated O hsat
  exact splitting_of_torsionFree_quotient O hO

end Q473.Polar
