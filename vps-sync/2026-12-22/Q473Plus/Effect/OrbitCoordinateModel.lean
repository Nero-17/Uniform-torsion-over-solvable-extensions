import Q473Plus.Effect.ChartStabilizer
import Q473Plus.Effect.CommonField
import Q473Plus.Effect.OrbitDescent
namespace Q473Plus.Effect.Atlas
variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ}
theorem joint_aut (σ : Ω ≃ₐ[k] Ω) (c : R → k) (D : PresentationCode R p)
    (t : Fin p → Ω) (x : Fin D.1 → Ω) (h : Joint.relation D.2.2.2 c t x) :
    Joint.relation D.2.2.2 c (σ ∘ t) (σ ∘ x) := by
  have eq (u : Fin p → Ω) (v : Fin D.1 → Ω) : Joint.relation D.2.2.2 c u v ↔
      Joint.relation D.2.2.2 (algebraMap k Ω ∘ c) u v := by
    apply exists_congr
    intro z
    exact Query.holds_common_field c (algebraMap k Ω ∘ c) (Ω := Ω)
      (fun r => by simp) (.atom D.2.2.2) (Sum.elim u (Sum.elim v z))
  exact (eq _ _).mpr (Joint.conjugate σ _ (fun r => σ.commutes (c r)) _ _ _ ((eq _ _).mp h))

theorem orbit_coordinate_model [IsAlgClosed Ω] [CharZero Ω] [CharZero k]
    (c : R → k) (D : PresentationCode R p)
    {valid : (Fin p → Ω) → Prop} {orbit : (Fin p → Ω) → (Fin p → Ω) → Prop}
    (ok : acceptable c valid orbit D)
    (models : ∀ t, valid t → ∃ n, ∃ z : Fin n → Ω,
      (∀ σ : Ω ≃ₐ[k] Ω, orbit (σ ∘ t) t ↔ ∀ j, σ (z j) = z j) ∧
      (¬ Algebra.IsAlgebraic k (IntermediateField.adjoin k (Set.range z)) →
        canonicalModel k (IntermediateField.adjoin k (Set.range z))))
    (t : Fin p → Ω) (x : Fin D.1 → Ω) (hx : Joint.relation D.2.2.2 c t x) :
    ¬ Algebra.IsAlgebraic k (IntermediateField.adjoin k (Set.range x)) →
      canonicalModel k (IntermediateField.adjoin k (Set.range x)) := by
  unfold acceptable at ok
  obtain ⟨n,z,stabilizer,model⟩ := models t (ok.source _ _ hx)
  have eq : IntermediateField.adjoin k (Set.range x) = IntermediateField.adjoin k (Set.range z) := by
    apply chart_stabilizer_coordinates
    intro σ
    rw [← stabilizer,← ok.separates _ _ _ _ (joint_aut σ c D t x hx) hx]
    exact ⟨fun h => funext h,fun h i => congrFun h i⟩
  rw [eq]
  exact model
end Q473Plus.Effect.Atlas
