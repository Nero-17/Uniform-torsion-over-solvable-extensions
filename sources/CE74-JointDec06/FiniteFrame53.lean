import TowerPeriod26FFree

namespace Q473Plus.Cad

/-- A point in the Galois-fixed locus of the diagonal quotient, retaining
the free regular frame and the original marking descent datum. -/
theorem finiteFrame53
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
        ∀ i : G, v m (i * g) = σ • v m i) ∧
      (∃! c : Γ → G, (∀ σ : Γ, c σ • m = σ • m) ∧
        (∀ (σ : Γ) (i : G), v m (i * c σ) = σ • v m i) ∧
        c 1 = 1 ∧ (∀ σ τ : Γ, c (σ * τ) = c τ * c σ)) := by
  obtain ⟨y, v, point, regular, equiv, lift⟩ :=
    markingAlgebraFixedPoint e he action commute free trans q diag field m
  exact ⟨y, v, point, regular, equiv, lift,
    freeFrameOrbitDescent m (v m) (regular m) lift⟩

end Q473Plus.Cad
