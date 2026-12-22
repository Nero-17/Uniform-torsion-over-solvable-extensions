import TowerCad20Arithmetic

namespace Q473Plus.Cad

/-- Right translation on the coordinates of the regular representation.
The separating function on markings commutes with the field action. -/
theorem framedRegularDescent
    {G M K Γ : Type*} [Group G] [MulAction G M]
    [Group Γ] [MulAction Γ M] [MulAction Γ K]
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m))
    (free : ∀ (m : M) (g : G), g • m = m → g = 1)
    (trans : ∀ m n : M, ∃ g : G, g • m = n)
    (f : M → K) (inj : Function.Injective f)
    (definedOver : ∀ (σ : Γ) (m : M), f (σ • m) = σ • f m)
    (m : M) :
    ∃ v : M → G → K,
      (∀ (g : G) (n : M) (i : G), v (g • n) i = v n (i * g)) ∧
      (∀ (n : M) (g : G), (∀ i, v n (i * g) = v n i) → g = 1) ∧
      (∀ (σ : Γ) (n : M) (i : G), v (σ • n) i = σ • v n i) ∧
      (∀ σ : Γ, ∃! g : G, g • m = σ • m ∧
        ∀ i : G, v m (i * g) = σ • v m i) := by
  refine ⟨fun n i => f (i • n), ?_, ?_, ?_, ?_⟩
  · intro g n i
    exact congrArg f (mul_smul i g n).symm
  · intro n g h
    apply free n g
    simpa using inj (h 1)
  · intro σ n i
    change f (i • (σ • n)) = σ • f (i • n)
    rw [← commute, definedOver]
  · intro σ
    obtain ⟨g, hg⟩ := trans m (σ • m)
    refine ⟨g, ⟨hg, ?_⟩, ?_⟩
    · intro i
      change f ((i * g) • m) = σ • f (i • m)
      rw [mul_smul, hg, ← commute, definedOver]
    · intro t ht
      have he : (g⁻¹ * t) • m = m := by
        rw [mul_smul, ht.1, ← hg, inv_smul_smul]
      exact (inv_mul_eq_one.mp (free m _ he)).symm

/-- Any diagonal invariant evaluated on the frame is fixed by the original
field action, with no passage to the stabilizer of the chosen marking. -/
theorem framedInvariantFixed
    {G M K Γ Y : Type*} [Group G] [MulAction G M]
    [Group Γ] [MulAction Γ M] [MulAction Γ K] [MulAction Γ Y]
    (q : M → (G → K) → Y)
    (diag : ∀ (g : G) (n : M) (w : G → K), q (g • n) (fun i => w (i * g)) = q n w)
    (field : ∀ (σ : Γ) (n : M) (w : G → K),
      q (σ • n) (fun i => σ • w i) = σ • q n w)
    (m : M) (w : G → K)
    (lift : ∀ σ : Γ, ∃! g : G, g • m = σ • m ∧
      ∀ i : G, w (i * g) = σ • w i) :
    ∀ σ : Γ, σ • q m w = q m w := by
  intro σ
  obtain ⟨g, ⟨hg, hw⟩, _⟩ := lift σ
  rw [← field, ← hg, ← funext hw]
  exact diag g m w

end Q473Plus.Cad
