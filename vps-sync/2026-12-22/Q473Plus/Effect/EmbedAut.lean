import Q473Plus.Effect.FrameConjugate
namespace Q473Plus.Effect.Atlas.Query
open RankTables MvPolynomial
variable {K k W R : Type} [Field K] [Field k] [Algebra K k] [IsAlgClosed k]
    [AddCommGroup W] [Module k W] {r m l t p : ℕ}

theorem slot_aut_line (σ : k ≃ₐ[K] k) (a : W ≃+ W)
    (ha : ∀ c : k, ∀ x, a (c • x) = σ c • a x)
    (e : (W ≃ₗ[k] (Fin r → k)) → Fin p → k) (slot : Fin r → Fin p)
    (v : W) (hv : v ≠ 0) (fix : ∃ b : k, b ≠ 0 ∧ a.symm v = b • v)
    (coord : ∀ f, e f ∘ slot = normalizeProjective (f v) (by simp [hv]))
    (f : W ≃ₗ[k] (Fin r → k)) :
    (σ ∘ e f) ∘ slot = e (conjugate_frame σ a ha f) ∘ slot := by
  obtain ⟨b,hb,h⟩ := fix
  rw [Function.comp_assoc,coord,coord]
  have he : conjugate_frame σ a ha f v = σ b • (σ ∘ f v) := by
    change σ ∘ f (a.symm v) = _
    rw [h,map_smul]
    ext; simp
  have hn : f v ≠ 0 := by simp [hv]
  have hn' : σ ∘ f v ≠ 0 := by
    intro H
    apply hn
    ext i
    apply σ.injective
    simpa using congrFun H i
  have aux (u : Fin r → k) (hu : u ≠ 0) (eq : u = σ b • (σ ∘ f v)) :
      σ ∘ normalizeProjective (f v) hn = normalizeProjective u hu := by
    subst u
    rw [normalizeProjective_scale _ hn' _ (by simpa using hb)]
    exact (normalizeProjective_aut _ hn σ.toRingEquiv hn').symm
  exact aux _ _ he

theorem embed_aut (σ : k ≃ₐ[K] k) (c : R → k) (hc : ∀ r, σ (c r) = c r)
    (one : R) (ambient : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (law : Fin t → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (slots : Fin m → Fin r → Fin p)
    (e : (W ≃ₗ[k] (Fin r → k)) → Fin p → k)
    (S : Set (Fin 1 → W)) (G : Set (Fin 3 → W))
    (hs : ∀ f z, holds c (coneQuery one ambient) (Sum.elim (e f) z) ↔ inFrame f z ∈ S)
    (hg : ∀ f z, holds c (coneQuery one law) (Sum.elim (e f) z) ↔ inFrame f z ∈ G)
    (v : Fin m → W) (hn : ∀ i, v i ≠ 0)
    (marks : ∀ i f, e f ∘ slots i = normalizeProjective (f (v i)) (by simp [hn]))
    (q : Query R (Fin p)) (valid : ∀ f, holds c q (e f))
    (sep : ∀ u y : Fin p → k, holds c q u → holds c q y →
      coneIdeal c ambient u = coneIdeal c ambient y → coneIdeal c law u = coneIdeal c law y →
      (∀ i, u ∘ slots i = y ∘ slots i) → u = y)
    (a : W ≃+ W) (ha : ∀ c : k, ∀ x, a (c • x) = σ c • a x)
    (st : ∀ z, a ∘ z ∈ S ↔ z ∈ S) (gt : ∀ z, a ∘ z ∈ G ↔ z ∈ G)
    (fix : ∀ i, ∃ b : k, b ≠ 0 ∧ a.symm (v i) = b • v i)
    (f : W ≃ₗ[k] (Fin r → k)) :
    σ ∘ e f = e (conjugate_frame σ a ha f) :=
  sep _ _ ((conjugate σ c hc q _).mpr (valid f)) (valid _)
    (cone_aut σ c hc one ambient e S hs a ha st f)
    (cone_aut σ c hc one law e G hg a ha gt f)
    (fun i => slot_aut_line σ a ha e (slots i) (v i) (hn i) (fix i) (marks i) f)
end Q473Plus.Effect.Atlas.Query
