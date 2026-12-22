import TowerPeriod25Separate

namespace Q473Plus.Cad

/-- A point in the Galois-fixed locus of the diagonal quotient, retaining
the free regular frame and the original marking descent datum. -/
theorem markingAlgebraFixedPoint
    {K A L M Γ G Y : Type*} [Field K] [Infinite K] [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Finite M] [Group Γ] [Group G]
    [MulAction G M] [MulAction Γ M] [MulAction Γ L] [MulAction Γ Y]
    (e : M → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ (σ : Γ) (m : M) (a : A), e (σ • m) a = σ • e m a)
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m))
    (free : ∀ (m : M) (g : G), g • m = m → g = 1)
    (trans : ∀ m n : M, ∃ g : G, g • m = n)
    (q : M → (G → L) → Y)
    (diag : ∀ (g : G) (n : M) (w : G → L), q (g • n) (fun i => w (i * g)) = q n w)
    (field : ∀ (σ : Γ) (n : M) (w : G → L),
      q (σ • n) (fun i => σ • w i) = σ • q n w)
    (m : M) :
    ∃ (y : {z : Y // ∀ σ : Γ, σ • z = z}) (v : M → G → L),
      (∀ n : M, q n (v n) = y.val) ∧
      (∀ (n : M) (g : G), (∀ i, v n (i * g) = v n i) → g = 1) ∧
      (∀ (σ : Γ) (n : M) (i : G), v (σ • n) i = σ • v n i) ∧
      (∀ σ : Γ, ∃! g : G, g • m = σ • m ∧
        ∀ i : G, v m (i * g) = σ • v m i) := by
  obtain ⟨f, inj, equiv⟩ := markingEquivariantSeparator e he action
  obtain ⟨v, shift, regular, definedOver, lift⟩ :=
    framedRegularDescent commute free trans f inj equiv m
  refine ⟨⟨q m (v m), framedInvariantFixed q diag field m (v m) lift⟩,
    v, ?_, regular, definedOver, lift⟩
  intro n
  obtain ⟨g, rfl⟩ := trans m n
  rw [funext (shift g m)]
  exact diag g m (v m)

end Q473Plus.Cad
