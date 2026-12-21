import Tate94K9

namespace Q473Plus.Effect.RankTables

variable {G K L R : Type*} [Group G] [Field K] [Field L] [Algebra K L]
  [CommRing R] [Algebra K R]

def freeOrbit98L9 (G L : Type*) [Group G] (z : Quotient (frameOrbit94J9 G L)) : Prop :=
  ∃ w : G → L, Quotient.mk (frameOrbit94J9 G L) w = z ∧
    ∀ g, (∀ i, w (g * i) = w i) → g = 1

theorem project98L9 {Γ : Type*} [Group Γ] [MulAction Γ L]
    (π : {w : G → L // ∀ g, (∀ i, w (g * i) = w i) → g = 1} → (R →ₐ[K] L))
    (orbit : ∀ x y : {w : G → L // ∀ g, (∀ i, w (g * i) = w i) → g = 1}, (∃ g : G, ∀ i, y.val i = x.val (g * i)) → π x = π y)
    (gal : ∀ (σ : Γ) (x y : {w : G → L // ∀ g, (∀ i, w (g * i) = w i) → g = 1}), (∀ i, y.val i = σ • x.val i) →
      ∀ a, π y a = σ • π x a) :
    ∃ f : {z // freeOrbit98L9 G L z} → (R →ₐ[K] L),
      (∀ (z : {z // freeOrbit98L9 G L z}) (x : {w : G → L // ∀ g, (∀ i, w (g * i) = w i) → g = 1}), Quotient.mk (frameOrbit94J9 G L) x.val = z.val → f z = π x) ∧
      ∀ (σ : Γ) (z t : {z // freeOrbit98L9 G L z}),
        orbitMap94K9 σ z.val = t.val →
        ∀ a, f t a = σ • f z a := by
  classical
  have rep (z : {z // freeOrbit98L9 G L z}) :
      ∃ x : {w : G → L // ∀ g, (∀ i, w (g * i) = w i) → g = 1},
        Quotient.mk (frameOrbit94J9 G L) x.val = z.val := by
    obtain ⟨w, hw, hf⟩ := z.property
    exact ⟨⟨w,hf⟩, hw⟩
  choose x hx using rep
  refine ⟨fun z => π (x z), ?_, ?_⟩
  · intro z y hy
    exact orbit (x z) y (Quotient.exact ((hx z).trans hy.symm))
  · intro σ z t h a
    rw [← hx z, ← hx t] at h
    have free : ∀ g, (∀ i, σ • (x z).val (g * i) = σ • (x z).val i) → g = 1 :=
      fun g hg => (x z).property g (fun i => (MulAction.injective σ) (hg i))
    let y : {w : G → L // ∀ g, (∀ i, w (g * i) = w i) → g = 1} :=
      ⟨fun i => σ • (x z).val i, free⟩
    have eq : π y = π (x t) := orbit y (x t) (Quotient.exact
      (show Quotient.mk (frameOrbit94J9 G L) y.val =
        Quotient.mk (frameOrbit94J9 G L) (x t).val from h))
    change π (x t) a = σ • π (x z) a
    rw [← eq]
    exact gal σ (x z) y (fun _ => rfl) a

theorem descendAffine98L9 (point : R →ₐ[K] L)
    (fixed : ∀ (σ : L ≃ₐ[K] L) a, point a = σ (point a))
    (constants : ∀ x : L, (∀ σ : L ≃ₐ[K] L, σ x = x) → ∃ c : K, algebraMap K L c = x) :
    ∃! p : R →ₐ[K] K, ∀ a, algebraMap K L (p a) = point a := by
  choose c hc using fun a => constants (point a) (fun σ => (fixed σ a).symm)
  have inj := (algebraMap K L).injective
  let p : R →ₐ[K] K :=
    { toFun := c
      map_zero' := inj (by rw [hc, map_zero, map_zero])
      map_one' := inj (by rw [hc, map_one, map_one])
      map_add' := fun a b => inj (by rw [hc, map_add, map_add, hc, hc])
      map_mul' := fun a b => inj (by rw [hc, map_mul, map_mul, hc, hc])
      commutes' := fun k => inj (by rw [hc, point.commutes]; rfl) }
  refine ⟨p, hc, ?_⟩
  intro q hq
  ext a
  exact inj ((hq a).trans (hc a).symm)


theorem fixedToRational98L9 {Γ : Type*} [Group Γ] [MulAction Γ L]
    (z : {z // freeOrbit98L9 G L z})
    (fixed : ∀ σ : Γ, orbitMap94K9 σ z.val = z.val)
    (f : {z // freeOrbit98L9 G L z} → (R →ₐ[K] L))
    (equiv : ∀ (σ : Γ) (t : {z // freeOrbit98L9 G L z}),
      orbitMap94K9 σ z.val = t.val → ∀ a, f t a = σ • f z a)
    (realize : ∀ σ : L ≃ₐ[K] L, ∃ γ : Γ, ∀ x : L, γ • x = σ x)
    (constants : ∀ x : L, (∀ σ : L ≃ₐ[K] L, σ x = x) → ∃ c : K, algebraMap K L c = x) :
    ∃! p : R →ₐ[K] K, ∀ a, algebraMap K L (p a) = f z a := by
  apply descendAffine98L9 (f z) _ constants
  intro σ a
  obtain ⟨γ,hγ⟩ := realize σ
  exact (equiv γ z (fixed γ) a).trans (hγ _)

end Q473Plus.Effect.RankTables

