import Q473Plus.Effect.PrimitiveDegree
import Q473Plus.Effect.ResidueCoordinates
import Q473Plus.Effect.ResidueEquations
import Q473Plus.Effect.FibreEquations

namespace Q473Plus.Effect.Degree
open Polynomial

theorem primitive_chart_1080 (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [CharZero K] {ι : Type} :
    ∃ a : L, IntermediateField.adjoin K {a} = ⊤ ∧ (minpoly K a).Monic ∧
      (minpoly K a).Separable ∧ (minpoly K a).natDegree = Module.finrank K L ∧
      ∀ x : ι → L, ∃! p : ι → Polynomial K,
        (∀ i, (p i).degree < (minpoly K a).degree) ∧
        (∀ i, Polynomial.aeval a (p i) = x i) ∧
        ∀ F : MvPolynomial ι K,
          (∀ j : Fin (Module.finrank K L),
            MvPolynomial.aeval (encodeFibre (Module.finrank K L) (minpoly K a) p)
              ((universalResidue (Module.finrank K L) F).coeff j.val) = 0) ↔
            MvPolynomial.aeval x F = 0 := by
  obtain ⟨a, ha, hm, hs, hd⟩ := exists_primitive_degree (K := K) (L := L)
  refine ⟨a, ha, hm, hs, hd, ?_⟩
  intro x
  choose p hp he using fun i => exists_coordinate a ha (x i)
  refine ⟨p, ⟨hp, he, ?_⟩, ?_⟩
  · intro F
    rw [fibre_equations _ hm hd p hp F, residue_zero_iff a p F, funext he]
  · rintro q ⟨hq, hqe, _⟩
    funext i
    calc
      q i = q i %ₘ minpoly K a := ((modByMonic_eq_self_iff hm).mpr (hq i)).symm
      _ = p i %ₘ minpoly K a := by
        apply modByMonic_eq_of_dvd_sub hm
        apply minpoly.dvd K a
        rw [map_sub, hqe, he, sub_self]
      _ = p i := (modByMonic_eq_self_iff hm).mpr (hp i)

end Q473Plus.Effect.Degree
