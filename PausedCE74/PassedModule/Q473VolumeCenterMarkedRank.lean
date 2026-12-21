import Q473VolumeFreeFibreRank

namespace Q473Plus.Cad

theorem volume_center_marked_rank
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
    (Finset.univ.filter fun s : S => mark (center s).1).card =
      ∑ c : C, if mark c then e c * Module.finrank K (U c) else 0 := by
  classical
  let E : (Σ q : Σ c, (A c →ₐ[ℂ] ℂ), Fin (e q.1)) ≃ S :=
    (Equiv.sigmaCongrRight (fun q : Σ c, (A c →ₐ[ℂ] ℂ) => chart q.1 q.2)).trans
      (Equiv.sigmaFiberEquiv center)
  have hc (x : Σ q : Σ c, (A c →ₐ[ℂ] ℂ), Fin (e q.1)) : center (E x) = x.1 :=
    (chart x.1.1 x.1.2 x.2).property
  have hind : (Finset.univ.filter fun s : S => mark (center s).1).card =
      ∑ s : S, if mark (center s).1 then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hind, ← Equiv.sum_comp E, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro c _
  have hcount := volume_free_fibre_center_count (basis c) (generic c) (closed c) (evaluation c)
  by_cases h : mark c <;> simp [hc, h, hcount, Nat.mul_comm]

#print axioms volume_center_marked_rank
end Q473Plus.Cad