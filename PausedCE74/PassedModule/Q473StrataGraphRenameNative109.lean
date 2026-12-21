import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
open MvPolynomial
theorem graphRenameNative109 {B X K : Type} [Field K]
    (u : B → K) (x : X → K) (z : MvPolynomial (B ⊕ X) K)
    (p q : List (MvPolynomial (B ⊕ X) K))
    (hx : (∀ f ∈ p, aeval (Sum.elim u x) f = 0) ∧
      (∀ f ∈ q, aeval (Sum.elim u x) f ≠ 0)) :
    let ρ : B ⊕ X → (B ⊕ Fin 1) ⊕ X := Sum.map Sum.inl id
    let v : (B ⊕ Fin 1) ⊕ X → K :=
      Sum.elim (Sum.elim u (fun _ : Fin 1 => aeval (Sum.elim u x) z)) x
    (∀ f ∈ (MvPolynomial.X (Sum.inl (Sum.inr 0)) - rename ρ z) ::
        p.map (fun g => rename ρ g), aeval v f = 0) ∧
    (∀ f ∈ q.map (fun g => rename ρ g), aeval v f ≠ 0) := by
  intro ρ v
  have he : (aeval v).comp (rename ρ (R := K)) = aeval (Sum.elim u x) := by
    ext i
    cases i <;> simp [ρ, v]
  have hev (g : MvPolynomial (B ⊕ X) K) :
      aeval v (rename ρ g) = aeval (Sum.elim u x) g :=
    DFunLike.congr_fun he g
  constructor
  · intro f hf
    rcases List.mem_cons.mp hf with h | h
    · subst f
      rw [map_sub, aeval_X, hev]
      exact sub_self _
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      rw [hev]
      exact hx.1 g hg
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    rw [hev]
    exact hx.2 g hg
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
