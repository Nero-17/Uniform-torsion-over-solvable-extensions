import s09_2267_tensor_repr
import s09_2267_actual_outer
import s09_2267_actual_image
import s09_2267_conj_repr
import s09_2267_block_lattice
import s09_2267_block_units
import s09_2286_0

namespace Q473.ActualMult2267
open scoped TensorProduct
open Polynomial Matrix Q473.CE74.Tensor2267 Q473.ConjRepr2267
open ActualExclusion17671.Q473.CE74.Swap17671
open Q473Plus.Lie.Nearby

theorem eval_one_nonzero (K : Type) [Field K] [CharZero K] (g : ℕ) :
    (F K g).eval 1 ≠ 0 := by
  rw [F, eval_mul, eval_X, one_mul, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro m hm
  rw [eval_sub, eval_pow, eval_mul, eval_natCast, eval_X, mul_one, eval_one]
  apply sub_ne_zero.mpr
  have lo : 2 ≤ m := (Finset.mem_Icc.mp hm).1
  have ne : m ^ 2 ≠ 1 := by nlinarith
  exact_mod_cast ne

variable {O K L V ι J T : Type} [CommRing O] [IsDomain O]
  [Field K] [CharZero K] [Field L] [Algebra O K] [FaithfulSMul O K]
  [Algebra K L] [Algebra O L] [IsScalarTower O K L]
  [CommRing V] [IsDomain V] [ValuationRing V] [Algebra O V]
  [Algebra V L] [IsScalarTower O V L] [IsFractionRing V L]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype T] [DecidableEq T] {n : ℕ} {d : Fin n → ℕ}

set_option maxHeartbeats 1600000 in
theorem actual_mult (R : Subalgebra O (Matrix ι ι O)) (b : Module.Basis J O R)
    (disc : (Q473.CE74.Tensor2267.gram (fun i => (b i).val)).det ≠ 0)
    (φ : (L ⊗[O] R) ≃ₐ[L] Blocks d L) (hd : ∀ i, d i ≠ 0)
    (ρK : K ⊗[O] R →ₐ[K] Matrix ι ι K)
    (ρL : L ⊗[O] R →ₐ[L] Matrix ι ι L)
    (hK : ∀ (a : K) (r : R) i j, ρK (a ⊗ₜ[O] r) i j = a * algebraMap O K (r.val i j))
    (hL : ∀ (a : L) (r : R) i j, ρL (a ⊗ₜ[O] r) i j = a * algebraMap O L (r.val i j)) :
    let E := ρK.range.map Matrix.toLinAlgEquiv'.toAlgHom
    ∀ (e : Module.Basis T K E) (u : T → E),
    (∀ i j, LinearMap.trace K (ι → K) ((e i).val * (u j).val) =
      if i = j then 1 else 0) →
    ∀ g : ℕ, aeval (S (fun i => (e i).val) (fun i => (u i).val)) (F K g) = 0 →
    ∃ (H G : Blocks d L) (ψ : (L ⊗[O] R) ≃ₐ[L] Blocks d L)
      (σ : Blocks d L →ₐ[L] Matrix ι ι L) (j : (V ⊗[O] R) →ₐ[O] (L ⊗[O] R)),
      (∀ i, G i * H i = 1 ∧ H i * G i = 1) ∧
      (∀ x i, ψ x i = H i * φ x i * G i) ∧
      Function.Injective σ ∧ (∀ x, σ (ψ x) = ρL x) ∧ Set.range σ = Set.range ρL ∧
      (∀ (c : V) (r : R), j (c ⊗ₜ[O] r) = algebraMap V L c ⊗ₜ[O] r) ∧
      (∀ y, ∃ B : Blocks d V,
        (∀ i, (B i).map (algebraMap V L) = ψ (j y) i) ∧
        σ (fun i => (B i).map (algebraMap V L)) = ρL (j y)) ∧
      (∀ B : Blocks d V, ∀ v ∈ BlockLattice2267.Z d V σ,
        σ (fun i => (B i).map (algebraMap V L)) *ᵥ v ∈ BlockLattice2267.Z d V σ) ∧
      ∃ (m : Fin n → ℕ) (a : (Σ i, Fin (m i) × Fin (d i)) ≃ ι) (P Q : Matrix ι ι L),
        Q * P = 1 ∧ BlockLattice2267.Z d V σ =
          Submodule.span V (Set.range (fun j => fun i => Q i j)) ∧
        (∀ i, 2 ≤ m i) ∧ CommonRepeated (fun X => P * σ X * Q) ∧
        ∀ i k c X r, (P * σ X * Q) r (a ⟨i,k,c⟩) =
          ∑ t, if r = a ⟨i,k,t⟩ then X i t c else 0 := by
  intro E e u dual g hz
  letI : Module.Free O R := Module.Free.of_basis b
  letI : Module.Finite O R := Module.Finite.of_basis b
  letI : FaithfulSMul O L := FaithfulSMul.trans O K L
  obtain ⟨τ, ht, hi, _, _⟩ := tensor_repr L R b disc
  have eq : ρL = τ := by
    apply DFunLike.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul c r =>
      rw [ht]
      ext i j
      rw [hL, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have inj : Function.Injective ρL := eq.symm ▸ hi
  obtain ⟨H,G,ψ,σ,j,hg,hψ,hσ,act,ran,hj,integral⟩ :=
    conj_repr (V := V) φ ρL inj
  have noRank : ∀ x y : ι → L, vecMulVec x y ∈ Set.range σ → vecMulVec x y = 0 := by
    intro x y hxy
    rw [ran] at hxy
    apply ActualExclusion17671.actual_outer L E e u dual (Pi.basisFun K ι) g hz
      (eval_one_nonzero K g) x y
    have image : (ActualExclusion17671.actual L E).map
        (LinearMap.toMatrixAlgEquiv ((Pi.basisFun K ι).baseChange L)).toAlgHom =
        ρL.range := ActualImage2267.actual_image R ρK ρL hK hL
    rw [image]
    exact hxy
  obtain ⟨fg,full,stable,st⟩ := BlockLattice2267.properties d V σ
  obtain ⟨hm,ho,hc,hdiag,mem,nz,proj,action⟩ := BlockUnits.block_units σ hσ
  let z : ∀ i, Fin (d i) := fun i => ⟨0, Nat.pos_of_ne_zero (hd i)⟩
  obtain ⟨m,a,P,Q,hq,span,lower,rep⟩ :=
    full_reduced_frame473 (BlockLattice2267.Z d V σ) fg full
      (BlockUnits.E σ) z hm ho hc hdiag st (Set.range σ) noRank
      (BlockUnits.D σ) mem nz proj σ (fun i X => X i)
      (fun i c X v => action X i c (z i) v)
  obtain ⟨common,cols⟩ := rep L id rfl
  refine ⟨H,G,ψ,σ,j,hg,hψ,hσ,act,ran,hj,integral,stable,m,a,P,Q,hq,span,lower,?_,?_⟩
  · simpa only [Matrix.map_id] using common
  · exact cols

#print axioms actual_mult
end Q473.ActualMult2267
