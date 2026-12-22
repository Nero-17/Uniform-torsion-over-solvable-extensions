import Q473Plus.Effect.FieldDiscriminant

namespace Q473Plus.Effect
open NumberField
variable {K : Type} [Field K] [DecidableEq K] {r : ℕ}

def traceColumn (r n : ℕ) : Fin r → ℤ :=
  (Encodable.decode (α := Fin r → ℤ) n).getD 0

def traceColumnTest (v : Fin r → K) (i j : Fin r) (n : ℕ) : Bool :=
  decide ((∑ k, traceColumn r n k • v k) = v i * v j)

def basisMatrixCode (v : Fin r → K)
    (hit : ∀ i j, ∃ n, traceColumnTest v i j n = true) :
    Fin r → Matrix (Fin r) (Fin r) ℤ :=
  fun i => Matrix.of fun k j => traceColumn r (Nat.find (hit i j)) k

variable [NumberField K]

theorem traceColumnTest_iff (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (v : Fin r → K) (hv : ∀ k, v k = (b k : K)) (i j : Fin r) (n : ℕ) :
    traceColumnTest v i j n = true ↔
      traceColumn r n = fun k => b.repr (b i * b j) k := by
  rw [traceColumnTest, decide_eq_true_eq]
  simp only [hv]
  have coe (u : Fin r → ℤ) :
      (∑ k, u k • (b k : K)) = ((∑ k, u k • b k : 𝓞 K) : K) := by
    change (∑ k, u k • (algebraMap (𝓞 K) K) (b k)) =
      (algebraMap (𝓞 K) K) (∑ k, u k • b k)
    simp only [map_sum, map_zsmul]
  rw [coe]
  change (((∑ k, traceColumn r n k • b k : 𝓞 K) : K) = ((b i * b j : 𝓞 K) : K)) ↔ _
  constructor
  · intro h
    have e : ∑ k, traceColumn r n k • b k = b i * b j := Subtype.ext h
    change traceColumn r n = b.equivFun (b i * b j)
    apply b.equivFun.symm.injective
    rw [b.equivFun.symm_apply_apply, Module.Basis.equivFun_symm_apply]
    exact e
  · intro h
    rw [h, b.sum_repr]

theorem basisMatrixCode_correct (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (v : Fin r → K) (hv : ∀ k, v k = (b k : K)) :
    ∃ hit : ∀ i j, ∃ n, traceColumnTest v i j n = true,
      (∀ i, basisMatrixCode v hit i = Algebra.leftMulMatrix b (b i)) ∧
      traceDiscriminant (basisMatrixCode v hit) = (NumberField.discr K).natAbs := by
  have hit : ∀ i j, ∃ n, traceColumnTest v i j n = true := by
    intro i j
    refine ⟨Encodable.encode (fun k => b.repr (b i * b j) k),
      (traceColumnTest_iff b v hv i j _).mpr ?_⟩
    simp [traceColumn]
  have table : ∀ i, basisMatrixCode v hit i = Algebra.leftMulMatrix b (b i) := by
    intro i
    ext k j
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    exact congrFun ((traceColumnTest_iff b v hv i j _).mp (Nat.find_spec (hit i j))) k
  exact ⟨hit, table, traceDiscriminant_eq b _ table⟩

end Q473Plus.Effect

