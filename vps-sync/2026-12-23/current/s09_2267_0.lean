import s09_2267_tensor_repr
import s09_2267_reptrace
import s09_2267_closed_split
import s09_2267_descend_coeff
import s09_2267_table_equiv

noncomputable section
namespace Q473.CE74.Tensor2267
open scoped TensorProduct
open Module Q473.DescendCoeff Q473.Table2267

variable {n : ℕ} (d : Fin n → ℕ)

abbrev UnitsIndex := Σ i : Fin n, Fin (d i) × Fin (d i)
abbrev Blocks (L : Type*) := ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) L

def unitsBasis (L : Type*) [Field L] : Basis (UnitsIndex d) L (Blocks d L) :=
  Pi.basis fun i => Matrix.stdBasis L (Fin (d i)) (Fin (d i))

lemma units_repr {L : Type*} [Field L] (x : Blocks d L) (i : UnitsIndex d) :
    (unitsBasis d L).repr x i = x i.1 i.2.1 i.2.2 := by
  unfold unitsBasis
  rw [Pi.basis_repr, Matrix.stdBasis, Basis.map_repr, LinearEquiv.trans_apply,
    Basis.repr_reindex_apply, Pi.basis_repr, Pi.basisFun_repr] <;> rfl

lemma units_map (K L : Type*) [Field K] [Field L] [Algebra K L]
    (u : UnitsIndex d) (i : Fin n) :
    (unitsBasis d K u i).map (algebraMap K L) = unitsBasis d L u i := by
  rcases u with ⟨j, a, b⟩
  unfold unitsBasis
  rw [Pi.basis_apply, Pi.basis_apply]
  by_cases h : i = j
  · subst i
    simp [Matrix.stdBasis_eq_single]
  · simp [Pi.single_eq_of_ne h] <;> ext <;> simp

def unitTable (K : Type*) [Field K] (u v t : UnitsIndex d) : K :=
  (unitsBasis d K).repr (unitsBasis d K u * unitsBasis d K v) t

lemma units_table (K L : Type*) [Field K] [Field L] [Algebra K L]
    (u v t : UnitsIndex d) :
    algebraMap K L (unitTable d K u v t) =
      (unitsBasis d L).repr (unitsBasis d L u * unitsBasis d L v) t := by
  unfold unitTable
  rw [units_repr, units_repr, Pi.mul_apply, Pi.mul_apply]
  change ((unitsBasis d K u t.1 * unitsBasis d K v t.1).map
    (algebraMap K L)) t.2.1 t.2.2 = _
  rw [Matrix.map_mul, units_map, units_map]

variable {O : Type*} [CommRing O] [IsDomain O]
  {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {R : Subalgebra O (Matrix ι ι O)} (b : Basis J O R)

def orderTable (K : Type*) [Field K] [Algebra O K] (i j k : J) : K :=
  algebraMap O K (b.repr (b i * b j) k)

lemma order_table (K L : Type*) [Field K] [Field L] [Algebra O K] [Algebra K L]
    [Algebra O L] [IsScalarTower O K L] (i j k : J) :
    algebraMap K L (orderTable b K i j k) =
      (b.baseChange L).repr (b.baseChange L i * b.baseChange L j) k := by
  rw [orderTable, ← IsScalarTower.algebraMap_apply O K L,
    Basis.baseChange_apply, Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

lemma table_criterion (K L : Type*) [Field K] [Field L] [Algebra O K] [Algebra K L]
    [Algebra O L] [IsScalarTower O K L]
    (P : Matrix (UnitsIndex d) J L) (Q : Matrix J (UnitsIndex d) L) :
    (∃ e : (L ⊗[O] R) ≃ₐ[L] Blocks d L,
      LinearMap.toMatrix (b.baseChange L) (unitsBasis d L) e.toLinearEquiv.toLinearMap = P ∧
      LinearMap.toMatrix (unitsBasis d L) (b.baseChange L) e.symm.toLinearEquiv.toLinearMap = Q)
      ↔ P * Q = 1 ∧ Q * P = 1 ∧ Compatible (orderTable b K) (unitTable d K) P := by
  rw [table_equiv (b.baseChange L) (unitsBasis d L) P Q]
  unfold Compatible
  simp only [order_table b K L, units_table d K L, mul_assoc]

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra O K] [FaithfulSMul O K]
  [Algebra K Ω] [Algebra O Ω] [IsScalarTower O K Ω] [IsAlgClosed Ω]
  [Algebra.IsAlgebraic K Ω]

theorem rep_semisimple (h : (gram (fun i => (b i).val)).det ≠ 0) :
    IsSemisimpleRing (K ⊗[O] R) ∧
    ∃ ρ : K ⊗[O] R →ₐ[K] Matrix ι ι K, Function.Injective ρ ∧
      (∀ (c : K) (x : R), ρ (c ⊗ₜ[O] x) = c • x.val.map (algebraMap O K)) ∧
      ∀ x ∈ Ring.jacobson ρ.range, ∀ y : ρ.range, Matrix.trace (x.val * y.val) = 0 := by
  obtain ⟨ρ, ht, hi, _, hd⟩ := tensor_repr K R b h
  let e := AlgEquiv.ofInjective ρ hi
  let c := (b.baseChange K).map e.toLinearEquiv
  have hc (i : J) : (c i).val = ρ (1 ⊗ₜ[O] b i) := by
    unfold c
    rw [Basis.map_apply, Basis.baseChange_apply]
    rfl
  have hd' : (gram (fun i => (c i).val)).det ≠ 0 := by
    simp only [hc]
    exact hd
  letI : IsSemisimpleRing ρ.range := Q473.RepTrace2267.semisimple ρ.range c hd'
  exact ⟨RingHom.isSemisimpleRing_of_surjective e.symm.toRingEquiv.toRingHom e.symm.surjective,
    ρ, hi, ht, Q473.RepTrace2267.radical_trace ρ.range⟩

/-- The two inverse coordinate matrices descend together. The algebra on
the left after descent is the extension of the original integral order. -/
theorem finite_split (h : (gram (fun i => (b i).val)).det ≠ 0) :
    IsSemisimpleRing (K ⊗[O] R) ∧
    ∃ (E : IntermediateField K Ω) (_ : FiniteDimensional K E)
      (m : ℕ) (s : Fin m → ℕ), (∀ i, NeZero (s i)) ∧
      Nonempty ((E ⊗[O] R) ≃ₐ[E] Blocks s E) := by
  letI : FaithfulSMul O Ω := FaithfulSMul.trans O K Ω
  refine ⟨(rep_semisimple b K h).1, ?_⟩
  obtain ⟨m, s, hs, ⟨φ⟩⟩ := closed_split Ω R b h
  let P := LinearMap.toMatrix (b.baseChange Ω) (unitsBasis s Ω)
    φ.toLinearEquiv.toLinearMap
  let Q := LinearMap.toMatrix (unitsBasis s Ω) (b.baseChange Ω)
    φ.symm.toLinearEquiv.toLinearMap
  obtain ⟨hp, hq, hc⟩ := (table_criterion s b K Ω P Q).mp ⟨φ, rfl, rfl⟩
  obtain ⟨E, hE, P₀, Q₀, _, _, hp₀, hq₀, hc₀⟩ :=
    descend (orderTable b K) (unitTable s K) P Q hp hq hc
  obtain ⟨ψ, _, _⟩ := (table_criterion s b K E P₀ Q₀).mpr ⟨hp₀, hq₀, hc₀⟩
  exact ⟨E, hE, m, s, hs, ⟨ψ⟩⟩

end Q473.CE74.Tensor2267
end
#print axioms Q473.CE74.Tensor2267.finite_split
