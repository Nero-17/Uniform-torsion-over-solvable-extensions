import Q473Plus.Effect.PairingQuery
namespace Q473Plus.Effect.Atlas.Query
open Matrix
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r m n : ℕ}

theorem pairing_query_move (c : R → k) (one : R) (z : Fin m → Fin m → R)
    (e : Fin m × Fin r × Fin r ≃ Fin n) (lift : Query R (Fin n ⊕ I))
    (x y : I → Ω) (F : (Matrix (Fin r) (Fin r) Ω)ˣ)
    (h : ∀ u v : Fin n → Ω, (∀ i l t, v (e (i,l,t)) =
      (F.val * Matrix.of (fun l t => u (e (i,l,t))) * (F⁻¹).val) l t) →
      holds c lift (Sum.elim u x) → holds c lift (Sum.elim v y)) :
    holds c (pairingQuery one z e lift) x → holds c (pairingQuery one z e lift) y := by
  simp only [pairingQuery, holds, pointPairTests, thetaTests, matrixAll_spec, thetaTest_spec]
  rintro ⟨u,hu,ht⟩
  let A := fun i => Matrix.of (fun l t => u (e (i,l,t)))
  let v := fun j => (F.val * A (e.symm j).1 * (F⁻¹).val) (e.symm j).2.1 (e.symm j).2.2
  have hv : ∀ i l t, v (e (i,l,t)) = (F.val * A i * (F⁻¹).val) l t := by simp [v]
  refine ⟨v,h u v hv hu,?_⟩
  intro i j
  have eq (i) : Matrix.of (fun l t => v (e (i,l,t))) = F.val * A i * (F⁻¹).val :=
    Matrix.ext (hv i)
  have mul (i j) : F.val * A i * (F⁻¹).val * (F.val * A j * (F⁻¹).val) =
      F.val * (A i * A j) * (F⁻¹).val := by
    calc
      _ = F.val * A i * ((F⁻¹).val * F.val) * A j * (F⁻¹).val := by simp only [mul_assoc]
      _ = _ := by rw [show (F⁻¹).val * F.val = 1 from F.inv_val, mul_one, mul_assoc F.val (A i) (A j)]
  change Matrix.of (fun l t => v (e (i,l,t))) * Matrix.of (fun l t => v (e (j,l,t))) =
    (algebraMap k Ω (c (z j i))) ^ 2 • (Matrix.of (fun l t => v (e (j,l,t))) *
      Matrix.of (fun l t => v (e (i,l,t))))
  have hij : A i * A j = (algebraMap k Ω (c (z j i))) ^ 2 • (A j * A i) := ht i j
  rw [eq,eq,mul,mul,hij,mul_smul_comm,smul_mul_assoc]
end Q473Plus.Effect.Atlas.Query

