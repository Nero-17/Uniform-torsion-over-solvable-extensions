import Q473Plus.Effect.QueryConjugate
namespace Q473Plus.Effect.Atlas.Query
open RankTables MvPolynomial
variable {K k W R : Type} [Field K] [Field k] [Algebra K k] [IsAlgClosed k]
    [AddCommGroup W] [Module k W] {r t l p : ℕ}

theorem inFrame_aut (σ : k ≃ₐ[K] k) (a : W ≃+ W)
    (ha : ∀ c : k, ∀ x, a (c • x) = σ c • a x)
    (f : W ≃ₗ[k] (Fin r → k)) (z : Fin t × Fin r → k) :
    inFrame (conjugate_frame σ a ha f) (σ ∘ z) = a ∘ inFrame f z := by
  funext i
  change a (f.symm (σ.symm ∘ (fun j => σ (z (i,j))))) = _
  simp [Function.comp_def,inFrame]

theorem cone_aut (σ : k ≃ₐ[K] k) (c : R → k) (hc : ∀ r, σ (c r) = c r)
    (one : R) (g : Fin l → Formula (R ⊕ Fin p) (Fin t × Fin r))
    (e : (W ≃ₗ[k] (Fin r → k)) → Fin p → k) (S : Set (Fin t → W))
    (points : ∀ f z, holds c (coneQuery one g) (Sum.elim (e f) z) ↔ inFrame f z ∈ S)
    (a : W ≃+ W) (ha : ∀ c : k, ∀ x, a (c • x) = σ c • a x)
    (stable : ∀ z, a ∘ z ∈ S ↔ z ∈ S)
    (f : W ≃ₗ[k] (Fin r → k)) :
    coneIdeal c g (σ ∘ e f) = coneIdeal c g (e (conjugate_frame σ a ha f)) := by
  apply ideal_eq_of_points (Ω := k) (coneIdeal_radical _ _ _) (coneIdeal_radical _ _ _)
  ext z
  obtain ⟨w,rfl⟩ : ∃ w, σ ∘ w = z := ⟨σ.symm ∘ z,by ext; simp⟩
  rw [← coneQuery_spec c one,← coneQuery_spec c one,← aut_elim,conjugate σ c hc,
    points,points,inFrame_aut,stable]

theorem slot_aut (σ : k ≃ₐ[K] k) (a : W ≃+ W)
    (ha : ∀ c : k, ∀ x, a (c • x) = σ c • a x)
    (e : (W ≃ₗ[k] (Fin r → k)) → Fin p → k) (slot : Fin r → Fin p)
    (v : W) (hv : v ≠ 0) (fix : a v = v)
    (coord : ∀ f, e f ∘ slot = normalizeProjective (f v) (by simp [hv]))
    (f : W ≃ₗ[k] (Fin r → k)) :
    (σ ∘ e f) ∘ slot = e (conjugate_frame σ a ha f) ∘ slot := by
  rw [Function.comp_assoc,coord,coord]
  have h : conjugate_frame σ a ha f v = σ ∘ f v := by
    change σ ∘ f (a.symm v) = _
    rw [show a.symm v = v from a.symm_apply_eq.mpr fix.symm]
  have hn : f v ≠ 0 := by simp [hv]
  have aux (u : Fin r → k) (hu : u ≠ 0) (eq : u = σ ∘ f v) :
      σ ∘ normalizeProjective (f v) hn = normalizeProjective u hu := by
    subst u
    exact (normalizeProjective_aut _ hn σ.toRingEquiv hu).symm
  exact aux _ _ h
end Q473Plus.Effect.Atlas.Query
