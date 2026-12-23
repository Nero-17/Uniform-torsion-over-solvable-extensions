import Mathlib

namespace Q473.Artin2574
open Module IsLocalRing

variable (K A : Type*) [Field K] [CommRing A] [Algebra K A] [IsLocalRing A]
  [FiniteDimensional K A]

theorem residueStep {I J : Submodule A A} (h : I ⋖ J) :
    Nonempty ((J ⧸ I.comap J.subtype) ≃ₗ[K] ResidueField A) ∧
      finrank K J = finrank K I + finrank K (ResidueField A) := by
  have simple := (covBy_iff_quot_is_simple h.le).mp h
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp simple
  have em : m = maximalIdeal A := IsLocalRing.eq_maximalIdeal hm
  subst m
  let iso : (J ⧸ I.comap J.subtype) ≃ₗ[K] ResidueField A := e.restrictScalars K
  refine ⟨⟨iso⟩, ?_⟩
  have small : finrank K (I.comap J.subtype) = finrank K I :=
    ((Submodule.comapSubtypeEquivOfLe h.le).restrictScalars K).finrank_eq
  have dim : finrank K (J ⧸ I.comap J.subtype) + finrank K (I.comap J.subtype) =
      finrank K J := ((I.comap J.subtype).restrictScalars K).finrank_quotient_add_finrank
  rw [iso.finrank_eq, small, add_comm] at dim
  exact dim.symm

theorem artinSeries (e : ℕ) (he : Module.length A A = e) :
    ∃ s : CompositionSeries (Submodule A A),
      s.head = ⊥ ∧ s.last = ⊤ ∧ s.length = e ∧
      finrank K s.head = 0 ∧ finrank K s.last = finrank K A ∧
      ∀ i : Fin s.length,
        Nonempty (((s i.succ) ⧸ (s i.castSucc).comap (s i.succ).subtype) ≃ₗ[K]
          ResidueField A) ∧
        finrank K (s i.succ) = finrank K (s i.castSucc) + finrank K (ResidueField A) := by
  letI : IsNoetherian A A := isNoetherian_of_tower K (inferInstance : IsNoetherian K A)
  letI : IsArtinian A A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  obtain ⟨s, h0, htop⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A A
  refine ⟨s, h0, htop, ?_, ?_, ?_, fun i => residueStep K A (s.step i)⟩
  · exact_mod_cast (Module.length_compositionSeries s h0 htop).trans he
  · rw [h0]
    exact finrank_zero_of_subsingleton
  · rw [htop]
    exact ((Submodule.topEquiv : (⊤ : Submodule A A) ≃ₗ[A] A).restrictScalars K).finrank_eq

end Q473.Artin2574
