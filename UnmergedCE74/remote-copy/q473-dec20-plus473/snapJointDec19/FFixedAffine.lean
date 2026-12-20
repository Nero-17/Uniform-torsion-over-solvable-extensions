import Mathlib

namespace Q473Plus.Cad

/-- Descent of an invariant geometric point in an affine chart.
The fixed-field test is stated pointwise so it also applies to infinite extensions. -/
theorem fixedAffinePoint473 {K L B Γ X : Type*}
    [Field K] [Field L] [Algebra K L] [CommRing B] [Algebra K B]
    [Group Γ] [MulAction Γ X] [MulAction Γ L]
    (fixed : ∀ z : L, (∀ σ : Γ, σ • z = z) → ∃ a : K, algebraMap K L a = z)
    (chart : X → (B →ₐ[K] L))
    (equiv : ∀ (σ : Γ) x b, chart (σ • x) b = σ • chart x b)
    (y : X) (hy : ∀ σ : Γ, σ • y = y) :
    ∃! p : B →ₐ[K] K, ∀ b, algebraMap K L (p b) = chart y b := by
  have liftable (b : B) : ∃ a : K, algebraMap K L a = chart y b := by
    apply fixed
    intro σ
    rw [← equiv, hy]
  choose f hf using liftable
  have inj := (algebraMap K L).injective
  let p : B →ₐ[K] K :=
    { toFun := f
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_one' := inj (by rw [hf, map_one, map_one])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, hf, hf])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, hf, hf])
      commutes' := fun a => inj ((hf _).trans ((chart y).commutes a)) }
  refine ⟨p, hf, ?_⟩
  intro q hq
  ext b
  exact inj ((hq b).trans (hf b).symm)

end Q473Plus.Cad
