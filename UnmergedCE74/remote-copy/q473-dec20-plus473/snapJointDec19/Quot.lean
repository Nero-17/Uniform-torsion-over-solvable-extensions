import ExactJoinEnd19Column
namespace Q473Plus.Lie.Nearby
open Matrix

theorem quotient_lattice_exact_range {R X Y : Type} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (q : R) (π : X →ₗ[R] Y) (t : Y →ₗ[R] X) (W : Set X)
    (inj : Function.Injective fun x : X => q • x)
    (ker : ∀ x, x ∈ W ↔ ∃ y, π x = q • y)
    (left : ∀ x, t (π x) = q • x) (right : ∀ y, π (t y) = q • y) :
    Set.range t = W := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (ker _).mpr ⟨y,right y⟩
  · intro hx
    obtain ⟨y,hy⟩ := (ker x).mp hx
    refine ⟨y,inj ?_⟩
    change q • t y = q • x
    rw [← map_smul,← hy,left]

theorem quotient_exact_column {R V Y : Type} [Field R] [Field V] {r d : ℕ}
    (j : R →+* V) (β : Fin r → V) (w : Fin d → V)
    (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R)
    (t : Y → Fin r → Fin d → R) (α : (Fin r → Fin d → R) → Y)
    (W : Set (Fin r → Fin d → R))
    (dual : Set.range t = W) (onto : Function.Surjective α)
    (blocks : ∀ x, act f x = t (α x))
    (line : ∀ x ∈ W, ∃ c : V, ∀ i, flat j β x i = w i * c)
    (nonzero : ∃ x ∈ W, ∃ i, flat j β x i ≠ 0) :
    Set.range (act f) = W ∧
      ∃ l u, columnBlock j β f l = vecMulVec w u ∧ columnBlock j β f l ≠ 0 := by
  have image : Set.range (act f) = W := by
    rw [← dual]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨α z,(blocks z).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := onto y
      exact ⟨z,blocks z⟩
  rw [← image] at line nonzero
  refine ⟨image,exact_column_nonzero_end19 j β w f (fun x => line _ ⟨x,rfl⟩) ?_⟩
  obtain ⟨x,⟨z,rfl⟩,i,hi⟩ := nonzero
  exact ⟨z,i,hi⟩

end Q473Plus.Lie.Nearby
