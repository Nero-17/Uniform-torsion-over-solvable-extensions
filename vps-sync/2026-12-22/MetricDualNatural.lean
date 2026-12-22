import Q473Plus.Effect.LevelConjugation

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem metric_dual_natural {K E D : Type} [Field K] [Ring E] [StarRing E]
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (polar : X.Points ≃ D) (action : Field.absoluteGaloisGroup K → D → D)
    (dual : E → D → D)
    (fixed : ∀ a x, polar (a • x) = action a (polar x))
    (adj : ∀ f x, polar ((identify (star f)).val x) = dual f (polar x))
    (detect : ∀ f g : E, (∀ (n : ℕ) (x : X.Points), (3:ℕ)^n • x = 0 →
      (identify f).val x = (identify g).val x) → f = g)
    (W : ℕ → Type) (pair : ∀ n, X.Points → D → W n)
    (twist : ∀ n, Field.absoluteGaloisGroup K → W n → W n)
    (perfect : ∀ (n : ℕ) (y z : X.Points), (3:ℕ)^n • y = 0 → (3:ℕ)^n • z = 0 →
      (∀ x : X.Points, (3:ℕ)^n • x = 0 → pair n x (polar y) = pair n x (polar z)) → y = z)
    (funct : ∀ n f (x y : X.Points), (3:ℕ)^n • x = 0 → (3:ℕ)^n • y = 0 →
      pair n x (dual f (polar y)) = pair n ((identify f).val x) (polar y))
    (equiv : ∀ n a (x y : X.Points), (3:ℕ)^n • x = 0 → (3:ℕ)^n • y = 0 →
      pair n (a • x) (polar (a • y)) = twist n a (pair n x (polar y))) :
    ∀ a f z, dual (realConjugation X identify a f) (action a z) = action a (dual f z) := by
  intro a f z
  have act (b : Field.absoluteGaloisGroup K) (n : ℕ) (x : X.Points)
      (hx : (3:ℕ)^n • x = 0) : (3:ℕ)^n • (b • x) = 0 := by
    rw [← smul_comm b, hx, smul_zero]
  have preserves (g : E) (n : ℕ) (x : X.Points) (hx : (3:ℕ)^n • x = 0) :
      (3:ℕ)^n • (identify g).val x = 0 := by
    rw [← map_nsmul, hx, map_zero]
  have comm : star (realConjugation X identify a f) = realConjugation X identify a (star f) := by
    apply detect
    intro n y hy
    apply perfect n _ _ (preserves _ n y hy) (preserves _ n y hy)
    intro x hx
    have h := act a⁻¹ n x hx
    have k := act a⁻¹ n y hy
    have e := funct n (realConjugation X identify a f) (a • (a⁻¹ • x)) (a • (a⁻¹ • y))
      (act a n _ h) (act a n _ k)
    rw [realConjugation_apply, equiv n a _ _ (preserves f n _ h) k] at e
    rw [← funct n f _ _ h k, ← adj f (a⁻¹ • y)] at e
    rw [← equiv n a _ _ h (preserves (star f) n _ k)] at e
    rw [← realConjugation_apply X identify a (star f) (a⁻¹ • y)] at e
    rw [smul_inv_smul, smul_inv_smul, ← adj] at e
    exact e
  obtain ⟨y,rfl⟩ := polar.surjective z
  rw [← fixed, ← adj, comm, realConjugation_apply, fixed, adj]

#print axioms metric_dual_natural
end Q473Plus.Effect.RankTables
