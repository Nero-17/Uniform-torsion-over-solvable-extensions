import Mathlib

namespace Q473.CE74.Gotzmann1152.Incidence
noncomputable section
open MvPolynomial
variable {n : ℕ} {L U B A R : Type} [Fintype L] [Fintype U] [Fintype B]
  [CommRing A] [CommRing R]

def equations (lower : L → MvPolynomial (Fin n) A)
    (b : B → Fin n →₀ ℕ) (c : U → Fin n →₀ ℕ) (a : U → B → A) : List A :=
  (Finset.univ : Finset (Fin n × L × B)).toList.map fun x =>
    (X x.1 * lower x.2.1).coeff (b x.2.2) +
      ∑ i, (X x.1 * lower x.2.1).coeff (c i) * a i x.2.2

def rowsSpan (φ : A →+* R) {I : Type} (rows : I → MvPolynomial (Fin n) A) :=
  Submodule.span R (Set.range fun i => MvPolynomial.map φ (rows i))

theorem equations_iff (φ : A →+* R)
    (lower : L → MvPolynomial (Fin n) A) (upper : U → MvPolynomial (Fin n) A)
    (b : B → Fin n →₀ ℕ) (c : U → Fin n →₀ ℕ) (a : U → B → A)
    (kernelRows : ∀ (v : Fin n) (l : L),
      X v * MvPolynomial.map φ (lower l) ∈ rowsSpan φ upper ↔
        ∀ j, (X v * MvPolynomial.map φ (lower l)).coeff (b j) +
          ∑ i, (X v * MvPolynomial.map φ (lower l)).coeff (c i) * φ (a i j) = 0) :
    (∀ g ∈ equations lower b c a, φ g = 0) ↔
      ∀ (v : Fin n) (f : MvPolynomial (Fin n) R), f ∈ rowsSpan φ lower →
        X v * f ∈ rowsSpan φ upper := by
  classical
  have mapped (v : Fin n) (l : L) (m : Fin n →₀ ℕ) :
      φ ((X v * lower l).coeff m) =
        (X v * MvPolynomial.map φ (lower l)).coeff m := by
    rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_X]
  constructor
  · intro h v f hf
    unfold rowsSpan at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨l, rfl⟩ := hf
      apply (kernelRows v l).mpr
      intro j
      have he := h _ (List.mem_map.mpr
        ⟨(v,l,j), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩ :
        _ ∈ equations lower b c a)
      simpa only [map_add, map_sum, map_mul, mapped] using he
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add f g _ _ hf hg =>
      rw [mul_add]
      exact Submodule.add_mem _ hf hg
    | smul r f _ hf =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hf
  · intro h g hg
    unfold equations at hg
    obtain ⟨⟨v,l,j⟩, _, rfl⟩ := List.mem_map.mp hg
    have he := (kernelRows v l).mp
      (h v _ (Submodule.subset_span (Set.mem_range_self l))) j
    simpa only [map_add, map_sum, map_mul, mapped] using he

end
end Q473.CE74.Gotzmann1152.Incidence
