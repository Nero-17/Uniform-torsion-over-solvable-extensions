import Mathlib

namespace Q473.CE74.Scale383

variable {ι : Type*} {R : Type*} [CommRing R]
    {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)]

def scale (ell : R) (d : ι → ℕ) : (∀ i, L i) →ₗ[R] (∀ i, L i) where
  toFun x i := ell ^ d i • x i
  map_add' x y := by funext i; exact smul_add _ _ _
  map_smul' r x := by funext i; exact smul_comm _ r (x i)

/-- Commuting summands have componentwise bracket. Both inputs are
whole tuples in F, so no independent choice of projections occurs. -/
def generators (F : Submodule R (∀ i, L i)) : Set (∀ i, L i) :=
  {z | ∃ x ∈ F, ∃ y ∈ F, (fun i => ⁅x i, y i⁆) = z}

def bracketSpan (F : Submodule R (∀ i, L i)) : Submodule R (∀ i, L i) :=
  Submodule.span R (generators F)

theorem scale_bracket (ell : R) (d : ι → ℕ) (F : Submodule R (∀ i, L i)) :
    bracketSpan (F.map (scale ell d)) =
      (bracketSpan F).map (scale ell (fun i => 2 * d i)) := by
  have pair (x y : ∀ i, L i) :
      (fun i => ⁅scale ell d x i, scale ell d y i⁆) =
      scale ell (fun i => 2 * d i) (fun i => ⁅x i, y i⁆) := by
    funext i
    change ⁅ell ^ d i • x i, ell ^ d i • y i⁆ = ell ^ (2 * d i) • ⁅x i, y i⁆
    rw [smul_lie, lie_smul, smul_smul, two_mul, pow_add]
  unfold bracketSpan
  rw [Submodule.map_span]
  apply congrArg (Submodule.span R)
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, (pair x y).symm⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, pair x y⟩

end Q473.CE74.Scale383
