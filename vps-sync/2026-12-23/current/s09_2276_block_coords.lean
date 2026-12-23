import s09_2276_block_lift

namespace Q473.BlockLift2276
open scoped TensorProduct
noncomputable section

abbrev Entry {n : ℕ} (d : Fin n → ℕ) := Σ i : Fin n, Fin (d i) × Fin (d i)

variable {n : ℕ} {d : Fin n → ℕ} {J : Type} [Fintype J] [DecidableEq J]

def readEntry (L : Type) (A : Blocks d L) (a : Entry d) : L :=
  A a.1 a.2.1 a.2.2

def flatten (L : Type) [CommRing L] (e : J ≃ Entry d) :
    Blocks d L ≃ₗ[L] (J → L) where
  toFun A k := readEntry L A (e k)
  invFun x i := Matrix.of fun a b => x (e.symm ⟨i,a,b⟩)
  left_inv A := by
    funext i
    ext a b
    change readEntry L A (e (e.symm ⟨i,a,b⟩)) = A i a b
    rw [e.apply_symm_apply]
    rfl
  right_inv x := by
    funext k
    change x (e.symm (e k)) = x k
    rw [e.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def entryBasis (L : Type) [CommRing L] (e : J ≃ Entry d) :
    Module.Basis J L (Blocks d L) :=
  (Pi.basisFun L J).map (flatten L e).symm

theorem entry_repr (L : Type) [CommRing L] (e : J ≃ Entry d) (A : Blocks d L) (k : J) :
    (entryBasis L e).repr A k = readEntry L A (e k) := by
  rw [entryBasis, Module.Basis.map_repr, LinearEquiv.symm_symm]
  change (Pi.basisFun L J).repr (flatten L e A) k = (flatten L e A) k
  rw [Pi.basisFun_repr]

variable {O V E R : Type} [CommRing O] [IsDomain O]
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra O V]
  [Field E] [Algebra O E] [Algebra V E] [IsScalarTower O V E] [IsFractionRing V E]
  [Ring R] [Algebra O R] [Module.Free O R] [Module.Finite O R]

theorem block_coords (ψ : (E ⊗[O] R) ≃ₐ[E] Blocks d E)
    (j : (V ⊗[O] R) →ₐ[O] (E ⊗[O] R))
    (hj : ∀ (c : V) (r : R), j (c ⊗ₜ[O] r) = algebraMap V E c ⊗ₜ[O] r)
    (integral : ∀ y, ∃ B : Blocks d V,
      ∀ i, (B i).map (algebraMap V E) = ψ (j y) i)
    (b : Module.Basis J O R) :
    ∃ (F : (V ⊗[O] R) →ₐ[V] Blocks d V) (e : J ≃ Entry d),
      (∀ y i, (F y i).map (algebraMap V E) = ψ (j y) i) ∧
      let cV := entryBasis V e
      let cE := entryBasis E e
      let P := LinearMap.toMatrix (b.baseChange V) cV F.toLinearMap
      P.map (algebraMap V E) =
        LinearMap.toMatrix (b.baseChange E) cE ψ.toLinearEquiv.toLinearMap ∧
      P.det ≠ 0 := by
  obtain ⟨F,hF,_⟩ := block_lift ψ j hj integral
  let src := (b.baseChange E).map ψ.toLinearEquiv
  let dst := entryBasis E (Equiv.refl (Entry d))
  let e : J ≃ Entry d := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis src).symm.trans (Module.finrank_eq_card_basis dst))
  refine ⟨F,e,hF,?_⟩
  let cV := entryBasis V e
  let cE := entryBasis E e
  let P := LinearMap.toMatrix (b.baseChange V) cV F.toLinearMap
  let Q := LinearMap.toMatrix (b.baseChange E) cE ψ.toLinearEquiv.toLinearMap
  have he : P.map (algebraMap V E) = Q := by
    ext a k
    simp only [P, Q, cV, cE, Matrix.map_apply, LinearMap.toMatrix_apply,
      Module.Basis.baseChange_apply, entry_repr]
    have h := hF ((1 : V) ⊗ₜ[O] b k) (e a).1
    rw [hj, map_one] at h
    exact congrArg (fun M => M (e a).2.1 (e a).2.2) h
  refine ⟨he, ?_⟩
  let T := LinearMap.toMatrix cE (b.baseChange E) ψ.toLinearEquiv.symm.toLinearMap
  have ht : T * Q = 1 := by
    have hcomp : ψ.toLinearEquiv.symm.toLinearMap.comp ψ.toLinearEquiv.toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact ψ.toLinearEquiv.symm_apply_apply x
    dsimp only [T,Q]
    rw [← LinearMap.toMatrix_comp, hcomp, LinearMap.toMatrix_id]
  change P.det ≠ 0
  intro hp
  have hq : Q.det = 0 := by
    rw [← he]
    change ((algebraMap V E).mapMatrix P).det = 0
    rw [← RingHom.map_det, hp, map_zero]
  have hdet := congrArg Matrix.det ht
  rw [Matrix.det_mul, hq, mul_zero, Matrix.det_one] at hdet
  exact zero_ne_one hdet

end
end Q473.BlockLift2276
