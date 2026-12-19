import Mathlib
namespace Q473Plus.Effect.Atlas.Query
variable {R : Type*} [CommRing R]

theorem quotient_divisor (I J : Ideal R) (f : R) (n : ℕ) :
    (J.map (Ideal.Quotient.mk I)) ^ n = Ideal.span {Ideal.Quotient.mk I f} ↔
    J ^ n ⊔ I = Ideal.span {f} ⊔ I := by
  let π := Ideal.Quotient.mk I
  have surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have eq : Ideal.span {π f} = Ideal.map π (Ideal.span {f}) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← Ideal.map_pow,eq,← (Ideal.comap_injective_of_surjective π surj).eq_iff,
    Ideal.comap_map_of_surjective' π surj, Ideal.comap_map_of_surjective' π surj]
  simp only [π,Ideal.mk_ker]

theorem quotient_divisor_generators {A : Type*} (I : Ideal R) (g : A → R) (f : R) :
    Ideal.span (Set.range g) ⊔ I = Ideal.span {f} ⊔ I ↔
    (∀ t, g t ∈ Ideal.span {f} ⊔ I) ∧ f ∈ Ideal.span (Set.range g) ⊔ I := by
  rw [le_antisymm_iff, sup_le_iff, sup_le_iff, Ideal.span_le, Ideal.span_le]
  simp [Set.range_subset_iff,le_sup_right]

theorem quotient_divisor_coefficients {A B : Type*} [Fintype A] [Fintype B]
    (a : B → R) (g : A → R) (f : R) :
    Ideal.span (Set.range g) ⊔ Ideal.span (Set.range a) =
      Ideal.span {f} ⊔ Ideal.span (Set.range a) ↔
    (∀ t, ∃ (u : R) (v : B → R), f*u + ∑ j, v j*a j = g t) ∧
      ∃ (u : A → R) (v : B → R), (∑ t, u t*g t) + ∑ j, v j*a j = f := by
  rw [quotient_divisor_generators]
  simp only [Submodule.mem_sup,Ideal.mem_span_singleton,Ideal.mem_span_range_iff_exists_fun,dvd_def]
  constructor
  · rintro ⟨h,⟨l,⟨u,rfl⟩,r,⟨v,rfl⟩,eq⟩⟩
    refine ⟨fun t => ?_,u,v,eq⟩
    obtain ⟨l,⟨w,rfl⟩,r,⟨z,rfl⟩,hz⟩ := h t
    exact ⟨w,z,hz⟩
  · rintro ⟨h,⟨u,v,eq⟩⟩
    refine ⟨fun t => ?_,_,⟨u,rfl⟩,_,⟨v,rfl⟩,eq⟩
    obtain ⟨w,z,hz⟩ := h t
    exact ⟨_,⟨w,rfl⟩,_,⟨z,rfl⟩,hz⟩
end Q473Plus.Effect.Atlas.Query
