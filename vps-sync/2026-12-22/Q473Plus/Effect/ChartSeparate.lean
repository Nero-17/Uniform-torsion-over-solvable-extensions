import Q473Plus.Effect.ChartNormal
import Q473Plus.Effect.GraphIdealRecover
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {r p l s n a b q t : ℕ}

theorem chart_separate (c : R → k) (one : R)
    (X : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (G : Fin s → Formula (R ⊕ Fin p) (Fin 3 × Fin r))
    (idx : Fin n ≃ TripleIndex r)
    (slots : (Fin a × Fin a) ⊕ (Fin b × Fin b) ≃ Fin p)
    (A : Ideal (MvPolynomial (Fin 1 × Fin r) Ω) → Submodule Ω (Fin a → Ω))
    (B : Ideal (MvPolynomial (Fin 1 × Fin n) Ω) → Submodule Ω (Fin b → Ω))
    (ca : (Fin q → Fin a) → ℕ) (ia : Function.Injective ca)
    (cb : (Fin t → Fin b) → ℕ) (ib : Function.Injective cb)
    (chart : Query R (Fin p))
    (normal : ∀ u : Fin p → Ω, holds c chart u →
      chartNormal ca (A (coneIdeal c X u)) (fun i j => u (slots (.inl (i,j)))) ∧
      chartNormal cb (B (graphIdeal c one G idx u)) (fun i j => u (slots (.inr (i,j))))) :
    ∀ u v : Fin p → Ω, holds c chart u → holds c chart v →
      coneIdeal c X u = coneIdeal c X v → coneIdeal c G u = coneIdeal c G v → u = v := by
  intro u v hu hv hx hg
  obtain ⟨ax,bx⟩ := normal u hu
  obtain ⟨ay,by'⟩ := normal v hv
  rw [hx] at ax
  rw [graphIdeal_of_coneIdeal_eq c one G idx u v hg] at bx
  have ea := chart_normal_unique ca ia _ _ _ ax ay
  have eb := chart_normal_unique cb ib _ _ _ bx by'
  funext z
  obtain ⟨z,rfl⟩ := slots.surjective z
  rcases z with ⟨i,j⟩ | ⟨i,j⟩
  · exact congrFun (congrFun ea i) j
  · exact congrFun (congrFun eb i) j
end Q473Plus.Effect.Atlas.Query

