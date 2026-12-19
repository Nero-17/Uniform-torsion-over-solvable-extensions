import Q473.CountBridge.EtaleModels
import Q473.CountBridge.FiniteDimension

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

universe u
variable {k : Type u} [Field k] {Y : Scheme.{u}}

/-- The subspace of any fibre in the locus has dimension at most the dimension
of the entire source. Both bounds are strict after adding one. -/
theorem Problem.rankBelow_of_dimensions (P : Problem k) {r d : ℕ}
    (hr : topologicalKrullDim P.X ≤ r) (hd : topologicalKrullDim P.B ≤ d) :
    P.rankBelow (r + 1) (d + 1) := by
  constructor
  · intro t _
    have h := topologicalKrullDim_subspace_le P.X {z : P.X | P.x z = t}
    exact (topologicalKrullDim_subspace_le {z : P.X // P.x z = t}
      {y | y.val ∈ P.locus}).trans_lt
        ((h.trans hr).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self r)))
  · exact ((topologicalKrullDim_subspace_le P.B P.parameters).trans hd).trans_lt
      (Nat.cast_lt.mpr (Nat.lt_succ_self d))

/-- For models of finite type the bounds on dimensions need not be part
of the geometric representability assumption. -/
def HasFiniteTypeEtaleWeilModels (y : Y ⟶ ptSpec k) (D : ℕ)
    (admissible : Problem k → Prop) : Prop :=
  ∀ e : ℕ, 0 < e → e ≤ D →
    ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra k R] [Algebra R A]
      [Algebra.FiniteType k R] [IsDomain R] [Module.Finite R A] [Module.Free R A],
      Module.finrank R A = e → IsFinite (Spec.algebraMap R A) →
      Etale (Spec.algebraMap R A) →
      ∃ (W : Scheme.{u}) (w : W ⟶ Spec (CommRingCat.of R)),
        Nonempty (WeilRepresentation (Spec.algebraMap R A) (Spec.algebraMap k R) y w) ∧
        admissible (onParameters w (Spec.algebraMap k R) Set.univ) ∧
        LocallyOfFiniteType (w ≫ Spec.algebraMap k R) ∧ QuasiCompact (w ≫ Spec.algebraMap k R)

theorem HasFiniteTypeEtaleWeilModels.affine {y : Y ⟶ ptSpec k} {D : ℕ}
    {admissible : Problem k → Prop} (H : HasFiniteTypeEtaleWeilModels y D admissible) :
    HasAffineEtaleWeilModels y D admissible := by
  intro e he hd R A _ _ _ _ _ _ _ _ hr hf het
  obtain ⟨W, w, hrep, ha, hlocal, hqc⟩ := H e he hd R A hr hf het
  obtain ⟨d, hD⟩ := exists_affine_dimension_bound k R
  obtain ⟨r, hW⟩ := exists_scheme_dimension_bound (w ≫ Spec.algebraMap k R)
  exact ⟨W, w, hrep, ha, r + 1, d + 1,
    Problem.rankBelow_of_dimensions (onParameters w (Spec.algebraMap k R) Set.univ) hW hD⟩

theorem HasFiniteTypeEtaleWeilModels.eligible [CharZero k] {y : Y ⟶ ptSpec k} {D : ℕ}
    {admissible : Problem k → Prop} (H : HasFiniteTypeEtaleWeilModels y D admissible) :
    HasEligibleWeilModels y D admissible :=
  H.affine.eligible

end Q473.CountBridge
