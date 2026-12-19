import Q473Plus.Effect.TransitionRule
import Q473Plus.Effect.ImageRefinement
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {n : ℕ}
  {X : Scheme.{0}} [IsIntegral X] {J : Type}

theorem differential_transitions (U : J → X.Opens) (p : X) (hp : ∀ i, p ∈ U i)
    (e : X.presheaf.stalk p ≃+* F)
    (b : J → Basis (Fin n) F (KaehlerDifferential K F))
    (r : ∀ i j, Γ(X,U i ⊓ U j))
    (regular : ∀ i j, e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ (r i j)) =
      (b j).det (b i)) :
    ∃ a : Transitions U, a.val = r := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨⟨r,fun _ i => isEmptyElim i,fun i => isEmptyElim i⟩,rfl⟩
  | inr h =>
    obtain ⟨k⟩ := h
    refine make_transitions U p hp e (fun i => (b i).det (b k))
      (fun i => ((b i).isUnit_det (b k)).ne_zero) r ?_
    intro i j
    rw [regular]
    exact (b j).det_mul_det (b i) (b k)

theorem differential_jacobian (b c : Basis (Fin n) F (KaehlerDifferential K F))
    (x : Fin n → F) (h : ∀ i, c i = D K F (x i)) :
    (Matrix.of fun i j => b.repr (D K F (x j)) i).det = b.det c := by
  rw [Basis.det_apply]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply,h]

theorem jacobian_transitions (U : J → X.Opens) (p : X) (hp : ∀ i, p ∈ U i)
    (e : X.presheaf.stalk p ≃+* F)
    (b : J → Basis (Fin n) F (KaehlerDifferential K F))
    (x : J → Fin n → F) (h : ∀ i k, b i k = D K F (x i k))
    (regular : ∀ i j, ∃ r : Γ(X,U i ⊓ U j),
      e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ r) =
      (Matrix.of fun k l => (b j).repr (D K F (x i l)) k).det) :
    ∃ a : Transitions U, ∀ i j, e (X.presheaf.germ (U i ⊓ U j) p ⟨hp i,hp j⟩ (a.val i j)) =
      (b j).det (b i) := by
  choose r hr using regular
  have eq (i j : J) := (hr i j).trans (differential_jacobian (b j) (b i) (x i) (h i))
  obtain ⟨a,ha⟩ := differential_transitions U p hp e b r eq
  exact ⟨a,ha.symm ▸ eq⟩
end
end Q473Plus.Effect.Payload
