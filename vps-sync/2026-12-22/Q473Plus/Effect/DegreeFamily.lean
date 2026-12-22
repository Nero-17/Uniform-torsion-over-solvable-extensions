import Q473Plus.Effect.GeometricFamily
import Q473Plus.Effect.FibreEquations

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry

variable {K J : Type} [Field K] {d : ℕ}

noncomputable def coefficientFamily (E : Set (MvPolynomial J K)) (d : ℕ) :
    Payload.GeometricFamily K where
  X := Spec (CommRingCat.of (MvPolynomial (Fin d ⊕ J × Fin d) K))
  B := Spec (CommRingCat.of (MvPolynomial (Fin d) K))
  π := Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename (R := K) (Sum.inl : Fin d → Fin d ⊕ J × Fin d)).toRingHom)
  t := Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))
  base := Set.univ
  total := {p | separableOpen K J d ∉ p.asIdeal ∧
    ∀ F ∈ E, ∀ i : Fin d, (universalResidue d F).coeff i.val ∈ p.asIdeal}

noncomputable def coefficientBase (a : Fin d → K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin d) K)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) a).toRingHom)

theorem coefficientBase_valid (E : Set (MvPolynomial J K)) (a : Fin d → K) :
    (coefficientFamily E d).valid (coefficientBase a) := by
  refine ⟨?_, Set.mem_univ _⟩
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := K) a).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact (MvPolynomial.aeval (R := K) a).commutes x

end Q473Plus.Effect.Degree
