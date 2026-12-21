import Mathlib

namespace Q473Plus.Cad

variable {G Q H : Type*} [Group G] [Group Q] [Group H]

theorem equal_fibres_of_equal_kernels (r : G →* Q) (χ : G →* H)
    (ker : r.ker = χ.ker) (x y : G) : r x = r y ↔ χ x = χ y := by
  have h : x⁻¹ * y ∈ r.ker ↔ x⁻¹ * y ∈ χ.ker := by rw [ker]
  change r (x⁻¹ * y) = 1 ↔ χ (x⁻¹ * y) = 1 at h
  simpa only [map_mul, map_inv, inv_mul_eq_one] using h

theorem faithful_descent (r : G →* Q) (χ : G →* H)
    (sur : Function.Surjective r) (ker : r.ker = χ.ker) :
    ∃ ψ : Q →* H, Function.Injective ψ ∧ ψ.comp r = χ := by
  choose s hs using sur
  have fibres := equal_fibres_of_equal_kernels r χ ker
  let ψ : Q →* H :=
    { toFun := fun q => χ (s q)
      map_one' := by
        exact ((fibres (s 1) 1).mp ((hs 1).trans (map_one r).symm)).trans (map_one χ)
      map_mul' := by
        intro x y
        change χ (s (x * y)) = χ (s x) * χ (s y)
        rw [← map_mul]
        apply (fibres _ _).mp
        rw [hs, map_mul, hs, hs] }
  refine ⟨ψ, ?_, ?_⟩
  · intro x y h
    exact (hs x).symm.trans (((fibres (s x) (s y)).mpr h).trans (hs y))
  · apply MonoidHom.ext
    intro x
    exact (fibres (s (r x)) x).mp (hs (r x))

theorem faithful_descent_apply (r : G →* Q) (χ : G →* H) (ψ : Q →* H)
    (comp : ψ.comp r = χ) (x : G) : ψ (r x) = χ x :=
  DFunLike.congr_fun comp x

theorem faithful_descent_range (r : G →* Q) (χ : G →* H) (ψ : Q →* H)
    (sur : Function.Surjective r) (comp : ψ.comp r = χ) : ψ.range = χ.range := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := sur q
    exact ⟨x, (faithful_descent_apply r χ ψ comp x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨r x, faithful_descent_apply r χ ψ comp x⟩

theorem faithful_descent_with_range (r : G →* Q) (χ : G →* H)
    (sur : Function.Surjective r) (ker : r.ker = χ.ker) :
    ∃ ψ : Q →* H, Function.Injective ψ ∧ ψ.comp r = χ ∧
      (∀ x, ψ (r x) = χ x) ∧ ψ.range = χ.range := by
  obtain ⟨ψ, inj, comp⟩ := faithful_descent r χ sur ker
  exact ⟨ψ, inj, comp, faithful_descent_apply r χ ψ comp,
    faithful_descent_range r χ ψ sur comp⟩

end Q473Plus.Cad
