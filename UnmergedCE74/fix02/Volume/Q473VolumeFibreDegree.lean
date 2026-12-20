import TowerStageDegree

namespace Q473Plus.Cad

/-- The fibre of reduction above the distinguished coset, without normality. -/
noncomputable def reductionBaseFibreEquiv {G : Type} [Group G] (A B : Subgroup G)
    (π : G ⧸ A → G ⧸ B) (reduce : ∀ g : G, π (↑g) = ↑g) :
    (B ⧸ A.comap B.subtype) ≃ {x : G ⧸ A // π x = ↑(1 : G)} := by
  let f : (B ⧸ A.comap B.subtype) → {x : G ⧸ A // π x = ↑(1 : G)} :=
    Quotient.lift (fun g : B => ⟨↑(g : G), by
      rw [reduce]
      exact (QuotientGroup.eq.mpr (by simpa using g.property :
        (1 : G)⁻¹ * (g : G) ∈ B)).symm⟩) (by
        intro a b hab
        apply Subtype.ext
        apply QuotientGroup.eq.mpr
        have hm := QuotientGroup.eq.mp (show (↑a : B ⧸ A.comap B.subtype) = ↑b from
          Quotient.sound hab)
        exact hm)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro h
        apply QuotientGroup.eq.mpr
        have hm := QuotientGroup.eq.mp (show (↑(a : G) : G ⧸ A) = ↑(b : G) from
          congrArg Subtype.val h)
        exact hm
  · rintro ⟨x, hx⟩
    induction x using Quotient.inductionOn with
    | _ g =>
      have he : (↑(1 : G) : G ⧸ B) = ↑g := hx.symm.trans (reduce g)
      have hg : g ∈ B := by simpa using QuotientGroup.eq.mp he
      exact ⟨↑(⟨g, hg⟩ : B), Subtype.ext rfl⟩

theorem reduction_base_fibre_degree {G : Type} [Group G]
    (H : Subgroup G) (U : ℕ → Subgroup G) (anti : Antitone U)
    (b j : ℕ) (hj : b ≤ j)
    (π : G ⧸ (H ⊔ U j) → G ⧸ (H ⊔ U b))
    (reduce : ∀ g : G, π (↑g) = ↑g) :
    (H ⊔ U j).index =
      Nat.card {x : G ⧸ (H ⊔ U j) // π x = ↑(1 : G)} * (H ⊔ U b).index := by
  rw [← Nat.card_congr (reductionBaseFibreEquiv _ _ π reduce)]
  exact (Subgroup.relIndex_mul_index
    (show H ⊔ U j ≤ H ⊔ U b from sup_le_sup le_rfl (anti hj))).symm

end Q473Plus.Cad
