import Q473Plus.Effect.ProjectivePairTests
namespace Q473Plus.Effect.Atlas.Query
open Matrix
variable {R I k Ω X : Type} [Field k] [Field Ω] [Algebra k Ω] [TopologicalSpace X]
  {r m n : ℕ} {S : Set X}

def pairingQuery (one : R) (z : Fin m → Fin m → R) (e : Fin m × Fin r × Fin r ≃ Fin n)
    (lift : Query R (Fin n ⊕ I)) : Query R I :=
  .some n (.both lift (.atom (pointPairTests one z (fun i l t => Sum.inl (e (i,l,t))))))

theorem pairingQuery_spec (c : R → k) (one : R) (z : Fin m → Fin m → R)
    (e : Fin m × Fin r × Fin r ≃ Fin n) (lift : Query R (Fin n ⊕ I)) (x : I → Ω)
    (d : ℕ) (hr : 0 < r) (hz : ∀ i j, c (z i j) ^ level d = 1)
    (w : Fin m → Fin m → Ω) (hw : ∀ i j, w i j ^ level d = 1)
    (U : Fin m → Matrix (Fin r) (Fin r) Ω)
    (B : Fin m → (Matrix (Fin r) (Fin r) Ω)ˣ)
    (dual : ∀ i, (B i).val * (U i)ᵀ = 1)
    (comm : ∀ i j, U i * U j = w i j ^ 2 • (U j * U i))
    (v : X → Fin r → Ω) (irr : IsIrreducible S) (nz : ∀ y ∈ S, v y ≠ 0)
    (span : Submodule.span Ω (v '' S) = ⊤)
    (closed : ∀ f : (Fin r → Ω) →ₗ[Ω] Ω, IsClosed {y | f (v y) = 0})
    (spec : ∀ u, holds c lift (Sum.elim u x) ↔
      ∃ A : Fin m → (Matrix (Fin r) (Fin r) Ω)ˣ,
        (∀ i l t, u (e (i,l,t)) = (A i).val l t) ∧
        ∀ i y, y ∈ S → ∃ b : Ω, (A i).val *ᵥ v y = b • ((B i).val *ᵥ v y)) :
    holds c (pairingQuery one z e lift) x ↔ ∀ i j, w i j = algebraMap k Ω (c (z i j)) := by
  simp only [pairingQuery,holds,spec]
  constructor
  · rintro ⟨u,⟨A,ha,same⟩,test⟩
    exact (projective_pair_tests c one z (fun i l t => Sum.inl (e (i,l,t))) (Sum.elim u x)
      d hr hz w hw U A B (fun i => Matrix.ext fun l t => ha i l t)
      dual comm v irr nz span closed same).mp test
  · intro eq
    let u := fun j => (B (e.symm j).1).val (e.symm j).2.1 (e.symm j).2.2
    have ent : ∀ i l t, u (e (i,l,t)) = (B i).val l t := by simp [u]
    refine ⟨u,⟨B,ent,fun i y _ => ⟨1,(one_smul Ω _).symm⟩⟩,?_⟩
    exact (projective_pair_tests c one z (fun i l t => Sum.inl (e (i,l,t))) (Sum.elim u x)
      d hr hz w hw U B B (fun i => Matrix.ext fun l t => ent i l t)
      dual comm v irr nz span closed (fun i y _ => ⟨1,(one_smul Ω _).symm⟩)).mpr eq
end Q473Plus.Effect.Atlas.Query
