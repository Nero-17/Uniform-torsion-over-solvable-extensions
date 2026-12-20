import TowerPeriod25Cover

namespace Q473Plus.Cad

variable {U H X : Type} [Group U] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H]

/-- Every left coset of an open subgroup meets the loop image. -/
theorem period25_dense_coset (γ : U →* H) (dense : DenseRange γ)
    (S : Subgroup H) (op : IsOpen (S : Set H)) :
    Function.Surjective (fun u : U => (↑(γ u) : H ⧸ S)) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ a =>
    have ho : IsOpen {b : H | a⁻¹ * b ∈ S} :=
      op.preimage (continuous_const.mul continuous_id)
    have ha : a ∈ {b : H | a⁻¹ * b ∈ S} := by
      change a⁻¹ * a ∈ S
      rw [inv_mul_cancel]
      exact S.one_mem
    obtain ⟨b, hb, ⟨u, rfl⟩⟩ := mem_closure_iff.mp (dense a) _ ho ha
    refine ⟨u, ?_⟩
    change (↑(γ u) : H ⧸ S) = ↑a
    exact (QuotientGroup.eq.mpr hb).symm

theorem period25_dense_endpoint (γ : U →* H) (dense : DenseRange γ)
    (S : Subgroup H) (op : IsOpen (S : Set H))
    (ρ : U →* Equiv.Perm X) (x : X)
    (connected : Function.Surjective (fun u : U => ρ u x))
    (stab : ∀ u, ρ u x = x ↔ γ u ∈ S) :
    ∃ e : (H ⧸ S) ≃ X, e (↑(1 : H)) = x ∧
      ∀ u : U, ∀ q : H ⧸ S, e (γ u • q) = ρ u (e q) :=
  period25_endpoint γ S ρ x (period25_dense_coset γ dense S op) connected stab

end Q473Plus.Cad
