import s09_2267_project_order

namespace Q473.ConjRepr2267
open scoped TensorProduct

abbrev Blocks {n : ℕ} (d : Fin n → ℕ) (L : Type) :=
  ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) L

variable {O V E R : Type} [CommRing O] [IsDomain O]
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra O V]
  [Field E] [Algebra O E] [Algebra V E] [IsScalarTower O V E] [IsFractionRing V E]
  [Ring R] [Algebra O R] [Module.Free O R] [Module.Finite O R]
  {n : ℕ} {d : Fin n → ℕ} {I : Type} [Fintype I] [DecidableEq I]

private def conjugate (P Q : Blocks d E) (qp : Q * P = 1) (pq : P * Q = 1) :
    Blocks d E ≃ₐ[E] Blocks d E where
  toFun A := P * A * Q
  invFun A := Q * A * P
  left_inv A := by simp only [← mul_assoc, qp, one_mul]; rw [mul_assoc, qp, mul_one]
  right_inv A := by simp only [← mul_assoc, pq, one_mul]; rw [mul_assoc, pq, mul_one]
  map_mul' A B := by simp only [mul_assoc]; rw [← mul_assoc Q P, qp, one_mul]
  map_add' A B := by rw [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, pq, mul_one]

theorem conj_repr (φ : (E ⊗[O] R) ≃ₐ[E] Blocks d E)
    (ρ : (E ⊗[O] R) →ₐ[E] Matrix I I E) (hρ : Function.Injective ρ) :
    ∃ (P Q : Blocks d E) (ψ : (E ⊗[O] R) ≃ₐ[E] Blocks d E)
      (σ : Blocks d E →ₐ[E] Matrix I I E) (j : (V ⊗[O] R) →ₐ[O] (E ⊗[O] R)),
      (∀ i, Q i * P i = 1 ∧ P i * Q i = 1) ∧
      (∀ x i, ψ x i = P i * φ x i * Q i) ∧
      Function.Injective σ ∧ (∀ x, σ (ψ x) = ρ x) ∧ Set.range σ = Set.range ρ ∧
      (∀ (c : V) (r : R), j (c ⊗ₜ[O] r) = algebraMap V E c ⊗ₜ[O] r) ∧
      ∀ y, ∃ B : Blocks d V,
        (∀ i, (B i).map (algebraMap V E) = ψ (j y) i) ∧
        σ (fun i => (B i).map (algebraMap V E)) = ρ (j y) := by
  let j : (V ⊗[O] R) →ₐ[O] (E ⊗[O] R) :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom O V E) (AlgHom.id O R)
  have hj (c : V) (r : R) : j (c ⊗ₜ[O] r) = algebraMap V E c ⊗ₜ[O] r := by
    unfold j
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  have block (i : Fin n) :
      ∃ P Q : Matrix (Fin (d i)) (Fin (d i)) E, Q * P = 1 ∧ P * Q = 1 ∧
        ∀ y k l, (P * φ (j y) i * Q) k l ∈ Set.range (algebraMap V E) := by
    obtain ⟨f,hf,_,_,_,_,P,Q,qp,pq,integral⟩ :=
      Q473.ProjectOrder2267.project_order (V := V) φ i
    have agree (y : V ⊗[O] R) : f y = φ (j y) i := by
      induction y using TensorProduct.inductionOn with
      | tmul c r =>
        rw [hf, hj]
        have h : algebraMap V E c ⊗ₜ[O] r = algebraMap V E c • ((1 : E) ⊗ₜ[O] r) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h, map_smul, Pi.smul_apply, IsScalarTower.algebraMap_smul]
      | add x y hx hy => rw [map_add, map_add, map_add, Pi.add_apply, hx, hy]
    exact ⟨P,Q,qp,pq,fun y => integral _ ⟨y,agree y⟩⟩
  choose P Q h using block
  have qp : Q * P = 1 := funext fun i => (h i).1
  have pq : P * Q = 1 := funext fun i => (h i).2.1
  let ψ := φ.trans (conjugate P Q qp pq)
  let σ := ρ.comp ψ.symm.toAlgHom
  have act (x : E ⊗[O] R) : σ (ψ x) = ρ x := by
    change ρ (ψ.symm (ψ x)) = ρ x
    rw [ψ.symm_apply_apply]
  refine ⟨P,Q,ψ,σ,j,fun i => ⟨(h i).1,(h i).2.1⟩,fun _ _ => rfl,
    hρ.comp ψ.symm.injective,act,?_,hj,?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      exact ⟨ψ.symm z,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨ψ x,act x⟩
  · intro y
    have pre (i : Fin n) (k l : Fin (d i)) :
        ∃ b : V, algebraMap V E b = ψ (j y) i k l := (h i).2.2 y k l
    choose b hb using pre
    let B : Blocks d V := fun i => Matrix.of (b i)
    have eq (i : Fin n) : (B i).map (algebraMap V E) = ψ (j y) i := by
      ext k l
      exact hb i k l
    exact ⟨B,eq,(congrArg σ (funext eq)).trans (act (j y))⟩

end Q473.ConjRepr2267
