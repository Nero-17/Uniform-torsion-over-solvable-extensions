import SearchProject21BoundGeo
import SearchLift19Equations
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query
variable {K Ω I : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem formulasStable (τ : Ω ≃ₐ[K] Ω) (t : Test K I) (x : I → Ω) :
    t.holds id (τ ∘ x) ↔ t.holds id x := by
  induction t with
  | zero p =>
    have h : τ.toAlgHom.comp (MvPolynomial.aeval x) =
        MvPolynomial.aeval (τ ∘ x) := by ext i; simp
    have he : MvPolynomial.aeval (τ ∘ x) (p.poly id) = τ (MvPolynomial.aeval x (p.poly id)) :=
      DFunLike.congr_fun h.symm _
    simp only [Test.holds,he,map_eq_zero_iff τ τ.injective]
  | neg a ha => simp only [Test.holds,ha]
  | conj a b ha hb => simp only [Test.holds,ha,hb]
  | disj a b ha hb => simp only [Test.holds,ha,hb]

theorem queryStable (τ : Ω ≃ₐ[K] Ω) (q : Query K I) (x : I → Ω) :
    holds id q (τ ∘ x) ↔ holds id q x := by
  induction q with
  | atom t => exact formulasStable τ t x
  | imp a b ha hb => simp only [holds,ha,hb]
  | both a b ha hb => simp only [holds,ha,hb]
  | all n a h =>
    have hs (y : Fin n → Ω) : τ ∘ Sum.elim y x = Sum.elim (τ ∘ y) (τ ∘ x) := by
      funext i; cases i <;> rfl
    simp only [holds]
    constructor
    · intro H y
      exact (h _).mp (by rw [hs]; exact H _)
    · intro H y
      have eq : τ ∘ (τ.symm ∘ y) = y := funext fun i => τ.apply_symm_apply _
      have hh := (h _).mpr (H (τ.symm ∘ y))
      rwa [hs,eq] at hh
  | some n a h =>
    have hs (y : Fin n → Ω) : τ ∘ Sum.elim y x = Sum.elim (τ ∘ y) (τ ∘ x) := by
      funext i; cases i <;> rfl
    simp only [holds]
    constructor
    · rintro ⟨y,hy⟩
      have eq : τ ∘ (τ.symm ∘ y) = y := funext fun i => τ.apply_symm_apply _
      exact ⟨τ.symm ∘ y,(h _).mp (by rw [hs,eq]; exact hy)⟩
    · rintro ⟨y,hy⟩
      exact ⟨τ ∘ y,by rw [← hs]; exact (h _).mpr hy⟩

theorem graphStable {r p : ℕ} (q : Query K (Fin r ⊕ Fin p)) (z : Fin p → K)
    (τ : Ω ≃ₐ[K] Ω) (y : Fin r → Ω)
    (h : holds id q (Sum.elim y (algebraMap K Ω ∘ z))) :
    holds id q (Sum.elim (τ ∘ y) (algebraMap K Ω ∘ z)) := by
  have he : τ ∘ Sum.elim y (algebraMap K Ω ∘ z) =
      Sum.elim (τ ∘ y) (algebraMap K Ω ∘ z) := by
    funext i
    cases i with
    | inl => rfl
    | inr j => exact τ.commutes (z j)
  rw [← he]
  exact (queryStable τ q _).mpr h
#print axioms graphStable
end Q473Plus.Effect.FiniteProof.Project19
