import Q473Plus.Effect.DifferentialInjection

namespace Q473Plus.Effect.Degree
open exteriorPower TensorProduct PiTensorProduct Module
variable {k F L M : Type} [Field k] [Field F] [Field L] [AddCommGroup M] [Module L M] {n : ℕ}

theorem tensor_alt_ne (v : Fin n → M) (hv : LinearIndependent L v) :
    toTensorPower L M n (ιMulti L n v) ≠ 0 := by
  classical
  let b := Module.Basis.extend hv.linearIndepOn_id
  let u : Fin n → hv.linearIndepOn_id.extend (Set.subset_univ (Set.range v)) :=
    fun i => ⟨v i, Module.Basis.subset_extend hv.linearIndepOn_id (Set.mem_range_self i)⟩
  have hu : Function.Injective u := fun _ _ h => hv.injective (congrArg Subtype.val h)
  have eq (i) : b (u i) = v i := by simp [b,u,Module.Basis.extend_apply_self]
  let d : Fin n → Module.Dual L M := fun j => b.coord (u j)
  have mat : Matrix.of (fun i j => d j (v i)) = 1 := by
    ext i j
    rw [Matrix.of_apply, ← eq i]
    simp [d,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,
      hu.eq_iff, Matrix.one_apply, eq_comm]
  intro hz
  have h := alternatingMapToDual_apply_ιMulti d v
  rw [mat,Matrix.det_one] at h
  change TensorPower.multilinearMapToDual L M n d (toTensorPower L M n (ιMulti L n v)) = 1 at h
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem differential_tensor_ne [Algebra k F] [Algebra k L] [Algebra F L]
    [IsScalarTower k F L] [CharZero k] (b : Module.Basis (Fin n) F (KaehlerDifferential k F)) :
    toTensorPower L _ n (ιMulti L n (fun i => KaehlerDifferential.map k k F L (b i))) ≠ 0 :=
  tensor_alt_ne _ (differential_independent b b.linearIndependent)

theorem product_tensor_ne {I : Type} [Fintype I] {V : I → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module L (V i)]
    (x : ∀ i, V i) (hx : ∀ i, x i ≠ 0) : PiTensorProduct.tprod L x ≠ 0 := by
  choose d hd using fun i => Module.Projective.exists_dual_eq_one L (hx i)
  let φ := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra L I L).compLinearMap d)
  intro h
  have hh := congrArg φ h
  simpa [φ,hd] using hh

end Q473Plus.Effect.Degree
