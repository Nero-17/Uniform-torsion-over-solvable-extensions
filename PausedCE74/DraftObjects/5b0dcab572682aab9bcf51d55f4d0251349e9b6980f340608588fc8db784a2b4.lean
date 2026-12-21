import Tate102N9

namespace Q473Plus.Effect.RankTables

theorem affineChart106P9 {K L : Type*} [Field K] [Field L] [Algebra K L]
    {Γ G : Type*} [Group Γ] [Group G] [MulAction Γ L]
    {X Y I : Type*} [MulAction Γ Y]
    (R : I → Type*) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    (base : X → Y) (j : ∀ i, (R i →ₐ[K] K) → X) (k : ∀ i, (R i →ₐ[K] L) → Y)
    (cover : ∀ y, ∃ i a, k i a = y)
    (mono : ∀ i, Function.Injective (k i))
    (square : ∀ i p, base (j i p) = k i ((IsScalarTower.toAlgHom K K L).comp p))
    (pull : ∀ i x a, base x = k i a → ∃ p, j i p = x)
    (conjugate : ∀ i a (σ : L ≃ₐ[K] L), ∃ γ : Γ, k i (σ.toAlgHom.comp a) = γ • k i a)
    (constants : ∀ x : L, (∀ σ : L ≃ₐ[K] L, σ x = x) → ∃ c : K, algebraMap K L c = x)
    (z : {z // freeOrbit98L9 G L z})
    (fixed : ∀ σ : Γ, orbitMap94K9 σ z.val = z.val)
    (π : {z // freeOrbit98L9 G L z} → Y)
    (equiv : ∀ (σ : Γ) (t : {z // freeOrbit98L9 G L z}),
      orbitMap94K9 σ z.val = t.val → π t = σ • π z) :
    ∃! x, base x = π z := by
  obtain ⟨i, a, ha⟩ := cover (π z)
  have hfix (σ : L ≃ₐ[K] L) (r : R i) : a r = σ (a r) := by
    obtain ⟨γ, hγ⟩ := conjugate i a σ
    have h : a = σ.toAlgHom.comp a := by
      apply mono i
      rw [hγ, ha]
      exact equiv γ z (fixed γ)
    exact DFunLike.congr_fun h r
  obtain ⟨p, hp, unique⟩ := descendAffine98L9 a hfix constants
  have eq : (IsScalarTower.toAlgHom K K L).comp p = a := by
    ext r
    exact hp r
  refine ⟨j i p, (square i p).trans ((congrArg (k i) eq).trans ha), ?_⟩
  intro x hx
  obtain ⟨q, hq⟩ := pull i x a (hx.trans ha.symm)
  have he : (IsScalarTower.toAlgHom K K L).comp q = a :=
    mono i ((square i q).symm.trans ((congrArg base hq).trans (hx.trans ha.symm)))
  exact hq.symm.trans (congrArg (j i) (unique q (fun r => DFunLike.congr_fun he r)))

end Q473Plus.Effect.RankTables
