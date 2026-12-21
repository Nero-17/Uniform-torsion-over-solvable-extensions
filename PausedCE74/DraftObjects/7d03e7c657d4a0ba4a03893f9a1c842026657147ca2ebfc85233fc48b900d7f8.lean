import Q473VolumeCenterMarkedRank
namespace Q473Plus.Cad
noncomputable def volume_chart_center_equiv
    {S C R K : Type} [Fintype S] [Fintype C] [CommRing R] [Field K]
    [Algebra R K] [Algebra R ℂ]
    {M U A I : C → Type} [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)]
    [∀ c, AddCommGroup (U c)] [∀ c, Module K (U c)]
    [∀ c, CommRing (A c)] [∀ c, Algebra ℂ (A c)]
    [∀ c, Fintype (A c →ₐ[ℂ] ℂ)] [∀ c, Fintype (I c)]
    (basis : ∀ c, Module.Basis (I c) R (M c))
    (generic : ∀ c, TensorProduct R K (M c) ≃ₗ[K] U c)
    (closed : ∀ c, TensorProduct R ℂ (M c) ≃ₗ[ℂ] A c)
    (evaluation : ∀ c, A c ≃ₐ[ℂ] ((A c →ₐ[ℂ] ℂ) → ℂ))
    (e : C → ℕ) (center : S → Σ c, (A c →ₐ[ℂ] ℂ))
    (chart : ∀ c (p : A c →ₐ[ℂ] ℂ), Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (mark : C → Prop) [DecidablePred mark] :
    ↥(Finset.univ.filter fun s : S => mark (center s).1) ≃
      (Σ y : ↥(Finset.univ.filter mark), Fin (e y.val) × Fin (Module.finrank K (U y.val))) := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_coe, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have mass := volume_center_marked_rank basis generic closed evaluation e center chart mark
  rw [← Finset.sum_filter] at mass
  exact mass.trans (Finset.sum_attach (Finset.univ.filter mark)
    (fun y => e y * Module.finrank K (U y))).symm
end Q473Plus.Cad
