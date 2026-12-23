import Mathlib

namespace Q473.CE74.Index2911

noncomputable def levelCosetEquiv {G : Type*} [Group G]
    (H D U : Subgroup G)
    (factor : ∀ g : G, ∃ h ∈ H, ∃ d ∈ D, h * d = g) :
    (D ⧸ (H ⊔ U).comap D.subtype) ≃ (G ⧸ (H ⊔ U)) := by
  let K := H ⊔ U
  let L := K.comap D.subtype
  have same (x y : D) :
      (QuotientGroup.mk x : D ⧸ L) = QuotientGroup.mk y ↔
      (QuotientGroup.mk (x : G) : G ⧸ K) = QuotientGroup.mk (y : G) := by
    rw [QuotientGroup.eq, QuotientGroup.eq]
    rfl
  let f : (D ⧸ L) → (G ⧸ K) :=
    Quotient.lift (fun x : D => (QuotientGroup.mk (x : G) : G ⧸ K)) (by
      intro x y h
      exact (same x y).mp (Quotient.sound h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact (same x y).mpr
  · intro a
    induction a using Quotient.inductionOn with
    | _ g =>
      obtain ⟨h, hh, d, hd, he⟩ := factor g⁻¹
      refine ⟨QuotientGroup.mk (⟨d⁻¹, D.inv_mem hd⟩ : D), ?_⟩
      change (QuotientGroup.mk d⁻¹ : G ⧸ K) = QuotientGroup.mk g
      rw [QuotientGroup.eq, inv_inv]
      have hg : g = d⁻¹ * h⁻¹ := by
        simpa using (congrArg Inv.inv he).symm
      rw [hg, mul_inv_cancel_left]
      exact (show H ≤ K from le_sup_left) (H.inv_mem hh)

#print axioms levelCosetEquiv
end Q473.CE74.Index2911
