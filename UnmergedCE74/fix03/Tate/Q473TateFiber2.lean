import Q473TateFrameAction

namespace Q473Plus.Cad.LevelThree
open TateFrame

/-- A surjective reduction whose kernel is exactly three times the lattice.
The marking cocycle is computed on any lift, independently of that lift. -/
theorem fiberCoordinatesModThree {g : ℕ} {Λ T Γ K A L : Type*}
    [AddCommGroup Λ] [AddCommGroup T] [Module (ZMod 3) T] [Group Γ]
    [Field K] [Infinite K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [MulAction Γ L]
    (r : Λ →+ T) (surj : Function.Surjective r)
    (ker : ∀ x, r x = 0 ↔ ∃ y : Λ, x = (3 : ℕ) • y)
    (R : Γ →* (Λ ≃ₗ[ℤ] Λ)) (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (reduce : ∀ σ x, r (R σ x) = ρ σ (r x))
    (e : Marking g T → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ σ m a, e (conjugate ρ σ m) a = σ • e m a)
    (m : Marking g T) :
    letI := geometricAction ρ g
    ∃ (f : Coordinates (Marking g T) L) (c : Γ → Change g),
      (∀ σ : Γ, σ • f = f) ∧
      (∀ a : Change g, (∀ i : Change g,
        f.val (reframe (i * a) m) = f.val (reframe i m)) → a = 1) ∧
      (∀ σ τ, c (σ * τ) = c τ * c σ) ∧
      (∀ σ i, f.val (reframe (i * c σ) m) = σ • f.val (reframe i m)) ∧
      (∀ v : Standard g, ∃ x : Λ, r x = m v ∧
        ∀ σ y, r (R σ y) = m ((c σ).symm v) ↔
          ∃ z : Λ, y - x = (3 : ℕ) • z) := by
  letI : MulAction Γ (Marking g T) := geometricAction ρ g
  obtain ⟨f, hf, free, c, ⟨hc, coord, _, mul⟩, _⟩ :=
    markingCoordinates ρ e he action m
  refine ⟨f, c, hf, free, mul, coord, ?_⟩
  intro v
  obtain ⟨x, hx⟩ := surj (m v)
  refine ⟨x, hx, ?_⟩
  intro σ y
  have hv : m ((c σ).symm v) = ρ σ (m v) :=
    DFunLike.congr_fun (hc σ) v
  calc
    r (R σ y) = m ((c σ).symm v) ↔ ρ σ (r y) = ρ σ (r x) := by
      rw [reduce σ y, hv, hx]
    _ ↔ r y = r x := (ρ σ).injective.eq_iff
    _ ↔ r (y - x) = 0 := by rw [map_sub, sub_eq_zero]
    _ ↔ ∃ z : Λ, y - x = (3 : ℕ) • z := ker (y - x)

end Q473Plus.Cad.LevelThree



