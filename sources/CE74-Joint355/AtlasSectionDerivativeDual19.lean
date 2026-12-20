import AtlasSectionDiffFrames19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open KaehlerDifferential
theorem differential_dual19 {K R : Type} [CommRing K] [CommRing R]
    [Algebra K R] {n : ℕ} (x : Fin n → R)
    (δ : Fin n → Derivation K R R)
    (h : ∀ i j, δ i (x j) = if j = i then 1 else 0) :
    ∃ u : KaehlerDifferential K R →ₗ[R] (Fin n → R),
      ∀ j i, u (D K R (x j)) i = if j = i then 1 else 0 := by
  refine ⟨LinearMap.pi (fun i => (δ i).liftKaehlerDifferential), ?_⟩
  intro j i
  simp [h]
theorem derivation_mem19 {K R M : Type} [CommRing K] [CommRing R]
    [Algebra K R] [AddCommGroup M] [Module K M] [Module R M]
    [IsScalarTower K R M] (S : Set R) (full : Algebra.adjoin K S = ⊤)
    (d : Derivation K R M) (P : Submodule R M) (h : ∀ x ∈ S, d x ∈ P) :
    ∀ x, d x ∈ P := by
  intro x
  have hx : x ∈ Algebra.adjoin K S := by rw [full]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => rw [d.map_algebraMap]; exact P.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [d.leibniz]
    exact P.add_mem (P.smul_mem x hy) (P.smul_mem y hx)
theorem coordinate_basis19 {K R : Type} [CommRing K] [CommRing R]
    [Algebra K R] {n : ℕ} (x : Fin n → R)
    (δ : Fin n → Derivation K R R)
    (h : ∀ i j, δ i (x j) = if j = i then 1 else 0)
    (S : Set R) (full : Algebra.adjoin K S = ⊤)
    (sp : ∀ y ∈ S, D K R y ∈ Submodule.span R (Set.range (fun i => D K R (x i)))) :
    ∃ b : Module.Basis (Fin n) R (KaehlerDifferential K R), ∀ i, b i = D K R (x i) := by
  obtain ⟨u,hu⟩ := differential_dual19 x δ h
  apply differential_basis19 _ u hu
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation K R]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact derivation_mem19 S full (D K R) _ sp y
#print axioms coordinate_basis19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
