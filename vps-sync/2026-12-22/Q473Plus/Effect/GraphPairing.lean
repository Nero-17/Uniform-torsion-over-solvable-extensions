import Q473Plus.Effect.LiftTests
namespace Q473Plus.Effect.Atlas.Query
open Matrix
variable {R k Ω X : Type} [Field k] [Field Ω] [Algebra k Ω] [TopologicalSpace X]
  {r m n p : ℕ} {S : Set X}

theorem graph_pairing (c : R → k) (one : R) (hone : c one = 1) (z : Fin m → Fin m → R)
    (e : Fin m × Fin r × Fin r ≃ Fin n) (mark : Fin m → Fin r → Fin p)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (x : Fin p → Ω)
    (d : ℕ) (hr : 0 < r) (hz : ∀ i j, c (z i j) ^ level d = 1)
    (w : Fin m → Fin m → Ω) (hw : ∀ i j, w i j ^ level d = 1)
    (U : Fin m → Matrix (Fin r) (Fin r) Ω)
    (B : Fin m → (Matrix (Fin r) (Fin r) Ω)ˣ)
    (dual : ∀ i, (B i).val * (U i)ᵀ = 1)
    (comm : ∀ i j, U i * U j = w i j ^ 2 • (U j * U i))
    (v : X → Fin r → Ω) (irr : IsIrreducible S) (nz : ∀ y ∈ S, v y ≠ 0)
    (span : Submodule.span Ω (v '' S) = ⊤)
    (closed : ∀ f : (Fin r → Ω) →ₗ[Ω] Ω, IsClosed {y | f (v y) = 0})
    (cone : ∀ y : Fin r → Ω, y ≠ 0 ∧ holds c variety (Sum.elim x (fun j => y j.2)) ↔ y ∈ v '' S)
    (add : ∀ i y, y ∈ S → ∀ u : Fin r → Ω, u ≠ 0 →
      (holds c graph (Sum.elim x (triple (v y) (x ∘ mark i) u)) ↔
        ∃ b : Ω, u = b • ((B i).val *ᵥ v y))) :
    holds c (pairingQuery one z e (liftTests one e mark variety graph)) x ↔
      ∀ i j, w i j = algebraMap k Ω (c (z i j)) := by
  refine pairingQuery_spec c one z e _ x d hr hz w hw U B dual comm v irr nz span closed ?_
  intro u
  rw [liftTests_spec c one hone]
  apply exists_congr
  intro A
  apply and_congr_right
  intro _
  have ne (i) (y) (hy : y ∈ S) : (A i).val *ᵥ v y ≠ 0 := by
    intro h
    apply nz y hy
    rw [← Matrix.one_mulVec (v y),← Units.inv_mul (A i),← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
  constructor
  · intro h i y hy
    exact (add i y hy _ (ne i y hy)).mp (h i _ ((cone _).mpr ⟨y,hy,rfl⟩))
  · intro h i t ht
    obtain ⟨y,hy,rfl⟩ := (cone t).mp ht
    exact (add i y hy _ (ne i y hy)).mpr (h i y hy)
end Q473Plus.Effect.Atlas.Query
