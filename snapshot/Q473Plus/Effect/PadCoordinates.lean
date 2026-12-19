import Q473Plus.Effect.ContactCoordinates
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K S I : Type} [Field K] [Field S] [Algebra K S] {n l : ℕ} {X : Scheme.{0}} [IsIntegral X]

def padCoordinates (A : Subalgebra K S) (lookup : Fin n → Option (Fin l))
    (v : Fin l → A) (i : Fin n) : A := (lookup i).elim 0 v

theorem pad_correct [Fintype I] (g : X ⟶ projective I) (e : Fin n ≃ I)
    (d : Fin l ≃ live g) (lookup : Fin n → Option (Fin l))
    (found : ∀ i q, lookup i = some q → (d q).val = e i)
    (missing : ∀ i, lookup i = none → ¬ Nonempty (g ⁻¹ᵁ coordOpen (e i)))
    (A : Subalgebra K S) (j : Spec (CommRingCat.of A) ⟶ X) (k : live g)
    (hk : ⊤ ≤ j ⁻¹ᵁ projectiveOpen g k) (v : Fin l → A)
    (hv : ∀ q, v q = chartScalar j hk (allRatio g (d q).val k)) (i : Fin n) :
    padCoordinates A lookup v i = chartScalar j hk (allRatio g (e i) k) := by
  unfold padCoordinates
  cases h : lookup i with
  | none =>
    have hz : allRatio g (e i) k = 0 := omitted_zero g _ (missing i h) k
    simp [hz,chartScalar]
  | some q =>
    rw [← found i q h]
    exact hv q

def liveLookup [DecidableEq I] (e : Fin n ≃ I) (d : Fin l → I) (i : Fin n) :=
  (List.finRange l).find? (fun q => decide (d q = e i))

theorem lookup_found [DecidableEq I] (e : Fin n ≃ I) (d : Fin l → I) (i : Fin n) (q : Fin l)
    (h : liveLookup e d i = some q) : d q = e i := by
  unfold liveLookup at h
  have a := List.find?_some h
  exact of_decide_eq_true a

theorem lookup_missing [DecidableEq I] (g : X ⟶ projective I) (e : Fin n ≃ I)
    (d : Fin l ≃ live g) (i : Fin n) (h : liveLookup e (fun q => (d q).val) i = none) :
    ¬ Nonempty (g ⁻¹ᵁ coordOpen (e i)) := by
  intro a
  let q := d.symm ⟨e i,a⟩
  unfold liveLookup at h
  have bad := List.find?_eq_none.mp h q (by simp)
  simp [q] at bad
end Q473Plus.Effect.Payload
