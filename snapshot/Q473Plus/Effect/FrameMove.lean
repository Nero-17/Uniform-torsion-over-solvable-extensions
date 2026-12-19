import Q473Plus.Effect.FrameImage
namespace Q473Plus.Effect.Atlas.Query
open RankTables Matrix MvPolynomial
variable {R k Ω Y : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p t l m : ℕ} {W : Y → Type} [∀ y, AddCommGroup (W y)] [∀ y, Module Ω (W y)]

theorem cone_after_change (c : R → k) (one : R) (a : Fin l → Formula (R ⊕ Fin p) (Fin t × Fin r))
    (M : (Matrix (Fin r) (Fin r) Ω)ˣ) (x y z : Fin p → Ω)
    (hy : ∀ u, holds c (coneQuery one a) (Sum.elim x u) ↔
      actTuple M.val u ∈ zeroLocus Ω (coneIdeal c a y))
    (hz : ∀ u, holds c (coneQuery one a) (Sum.elim x u) ↔
      actTuple M.val u ∈ zeroLocus Ω (coneIdeal c a z)) :
    coneIdeal c a y = coneIdeal c a z := by
  apply ideal_eq_of_points (Ω := Ω) (coneIdeal_radical _ _ _) (coneIdeal_radical _ _ _)
  ext u
  obtain ⟨v,rfl⟩ := (actTuple_bijective M).surjective u
  exact (hy v).symm.trans (hz v)

theorem exists_frame_move {s : ℕ} (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (b : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (slots : Fin m → Fin r → Fin p)
    (embed : ∀ y, (W y ≃ₗ[Ω] (Fin r → Ω)) → Fin p → Ω)
    (S : ∀ y, Set (Fin 1 → W y)) (G : ∀ y, Set (Fin 3 → W y))
    (hs : ∀ y f z, holds c (coneQuery one a) (Sum.elim (embed y f) z) ↔ inFrame f z ∈ S y)
    (hg : ∀ y f z, holds c (coneQuery one b) (Sum.elim (embed y f) z) ↔ inFrame f z ∈ G y)
    (v : ∀ y, Fin m → W y) (hv : ∀ y i, v y i ≠ 0)
    (marks : ∀ y i f, embed y f ∘ slots i = normalizeProjective (f (v y i)) (by simp [hv]))
    (valid : Query R (Fin p)) (ok : ∀ y f, holds c valid (embed y f))
    (sep : ∀ u y : Fin p → Ω, holds c valid u → holds c valid y →
      coneIdeal c a u = coneIdeal c a y → coneIdeal c b u = coneIdeal c b y →
      (∀ i, u ∘ slots i = y ∘ slots i) → u = y) :
    ∃ move : ((Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) → (Fin p → Ω) → Fin p → Ω,
      ∀ y f g, move g (embed y f) = embed y (f.trans g) := by
  classical
  let rep := fun x => ∃ y f, embed y f = x
  refine ⟨fun g x => if h : rep x then embed h.choose (h.choose_spec.choose.trans g) else x, ?_⟩
  intro y f g
  have h : rep (embed y f) := ⟨y,f,rfl⟩
  simp only [dif_pos h]
  obtain ⟨M,rfl⟩ := frameEquiv.surjective g
  suffices ∀ (u : Y) (e : W u ≃ₗ[Ω] (Fin r → Ω)), embed u e = embed y f →
      embed u (e.trans (frameEquiv M)) = embed y (f.trans (frameEquiv M)) from
    this h.choose h.choose_spec.choose h.choose_spec.choose_spec
  intro u e eq
  refine sep _ _ (ok _ _) (ok _ _) ?_ ?_ ?_
  · exact cone_after_change c one a M (embed y f) _ _
      (by rw [← eq]; exact cone_change c one a (embed u) (S u) (hs u) e M)
      (cone_change c one a (embed y) (S y) (hs y) f M)
  · exact cone_after_change c one b M (embed y f) _ _
      (by rw [← eq]; exact cone_change c one b (embed u) (G u) (hg u) e M)
      (cone_change c one b (embed y) (G y) (hg y) f M)
  · intro i
    have h₁ := slot_change (embed u) (slots i) (v u i) (hv u i) (marks u i) e M
    rw [eq] at h₁
    obtain ⟨_,h₁⟩ := h₁
    obtain ⟨_,h₂⟩ := slot_change (embed y) (slots i) (v y i) (hv y i) (marks y i) f M
    exact h₁.trans h₂.symm
end Q473Plus.Effect.Atlas.Query
