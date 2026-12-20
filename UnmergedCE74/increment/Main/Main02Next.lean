import IImageGalois

namespace Q473.ITateProd
open Q473.Variety

variable {K : Type} [Field K] {A : AbelianVariety K} {p : ℕ} [Fact p.Prime]
  {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]

noncomputable def primaryInBasis473
    (b : geometricTate A p ≃ₗ[ℤ_[p]] V) :
    Field.absoluteGaloisGroup K →* (V ≃ₗ[ℤ_[p]] V) where
  toFun g := (b.symm.trans (primaryGaloisRep A p g)).trans b
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change b (primaryGaloisRep A p 1 (b.symm v)) = v
    rw [map_one]
    exact b.apply_symm_apply v
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro v
    change b (primaryGaloisRep A p (g * h) (b.symm v)) =
      b (primaryGaloisRep A p g (b.symm (b (primaryGaloisRep A p h (b.symm v)))))
    rw [map_mul, b.symm_apply_apply]
    rfl

theorem primaryInBasis473_range
    (b c : geometricTate A p ≃ₗ[ℤ_[p]] V) :
    (fun t => (b.symm.trans c) * t * (b.symm.trans c)⁻¹) ''
        Set.range (primaryInBasis473 b) = Set.range (primaryInBasis473 c) := by
  have eq (g : Field.absoluteGaloisGroup K) :
      (b.symm.trans c) * primaryInBasis473 b g * (b.symm.trans c)⁻¹ =
        primaryInBasis473 c g := by
    apply LinearEquiv.ext
    intro v
    change c (b.symm (b (primaryGaloisRep A p g (b.symm (b (c.symm v)))))) =
      c (primaryGaloisRep A p g (c.symm v))
    simp
  ext t
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (eq g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, eq g⟩

end Q473.ITateProd
