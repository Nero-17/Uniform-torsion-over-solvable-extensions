import Q473VolumeCenterMarkedRank

namespace Q473Plus.Cad

variable {S C : Type} {P : C → Type} {e : C → ℕ}

noncomputable def volume_cycle_center_disc (center : S → Σ c, P c)
    (E : (Σ q : Σ c, P c, Fin (e q.1)) ≃ S)
    (hc : ∀ q j, center (E ⟨q,j⟩) = q) (q : Σ c, P c) :
    Fin (e q.1) ≃ {s // center s = q} := by
  let f : Fin (e q.1) → {s // center s = q} :=
    fun j => ⟨E ⟨q,j⟩, hc q j⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j k h
    have he : (Sigma.mk q j : Σ q : Σ c, P c, Fin (e q.1)) = ⟨q,k⟩ :=
      E.injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj he).2
  · rintro ⟨s, hs⟩
    obtain ⟨⟨r,j⟩, rfl⟩ := E.surjective s
    have hr : r = q := (hc r j).symm.trans hs
    subst r
    exact ⟨j, Subtype.ext rfl⟩

theorem volume_cycle_center_marked [Fintype S] [Fintype C] [DecidableEq C]
    [∀ c, Fintype (P c)] (center : S → Σ c, P c)
    (E : (Σ q : Σ c, P c, Fin (e q.1)) ≃ S)
    (hc : ∀ q j, center (E ⟨q,j⟩) = q)
    (labels : Finset C) (marked : S → Prop) [DecidablePred marked]
    (same : ∀ s, marked s ↔ (center s).1 ∈ labels)
    (deg : C → ℕ) (count : ∀ c, Fintype.card (P c) = deg c) :
    (Finset.univ.filter marked).card = ∑ c ∈ labels, e c * deg c := by
  have hind : (Finset.univ.filter marked).card =
      ∑ s : S, if marked s then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hind, ← Equiv.sum_comp E, Fintype.sum_sigma, Fintype.sum_sigma]
  calc
    _ = ∑ c : C, if c ∈ labels then e c * deg c else 0 := by
      refine Finset.sum_congr rfl ?_
      intro c _
      by_cases h : c ∈ labels <;> simp [same, hc, h, count, Nat.mul_comm]
    _ = _ := by rw [← Finset.sum_filter]; simp

theorem volume_cycle_center_attached [Fintype S] [Fintype C] [DecidableEq C]
    [∀ c, Fintype (P c)] (center : S → Σ c, P c)
    (E : (Σ q : Σ c, P c, Fin (e q.1)) ≃ S)
    (hc : ∀ q j, center (E ⟨q,j⟩) = q)
    (labels : Finset C) (marked : S → Prop) [DecidablePred marked]
    (same : ∀ s, marked s ↔ (center s).1 ∈ labels)
    (deg : C → ℕ) (count : ∀ c, Fintype.card (P c) = deg c) :
    (Finset.univ.filter marked).card = ∑ c : ↥labels, e c.val * deg c.val := by
  rw [volume_cycle_center_marked center E hc labels marked same deg count]
  exact (Finset.sum_attach labels (fun c => e c * deg c)).symm

end Q473Plus.Cad
