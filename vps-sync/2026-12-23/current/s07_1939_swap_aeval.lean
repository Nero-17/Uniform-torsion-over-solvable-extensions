import s06_17671_swap_basechange
import s07_1939_swap_numerator

namespace Q473.CE74.SwapEval1939
open scoped TensorProduct Kronecker
open Polynomial SwapNumerator
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {n : ℕ} (E : I → Matrix J J ℤ) (e : J × J ≃ Fin n)
    (K : Type*) [Field K]

def op : Module.End K ((J → K) ⊗[K] (J → K)) :=
  Swap17671.S (fun i => Matrix.toLin' (rep E K i)) (fun i => Matrix.toLin' (dual E K i))

def coords := LinearMap.toMatrixAlgEquiv
  (((Pi.basisFun K J).tensorProduct (Pi.basisFun K J)).reindex e)

theorem matrix_op : coords e K (op E K) = SwapNumerator.S E e K := by
  let b := (Pi.basisFun K J).tensorProduct (Pi.basisFun K J)
  have h : LinearMap.toMatrix b b (op E K) = ∑ i, rep E K i ⊗ₖ dual E K i := by
    simp only [op, Swap17671.S, map_sum, b, TensorProduct.toMatrix_map,
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  unfold SwapNumerator.S
  rw [← h]
  change LinearMap.toMatrix (b.reindex e) (b.reindex e) (op E K) = _
  ext i j
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply]

private theorem indices_set (g : ℕ) :
    (SwapClear.indices g).toFinset = Finset.Icc 2 (2*g) := by
  ext m
  rw [List.mem_toFinset, SwapClear.indices, List.mem_reverse, List.mem_iff_getElem,
    Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [List.getElem_drop, List.getElem_range] at he
    simp only [List.length_drop, List.length_range] at hi
    omega
  · intro hm
    refine ⟨m - 2, by simp only [List.length_drop, List.length_range]; omega, ?_⟩
    rw [List.getElem_drop, List.getElem_range]
    omega

private theorem poly_list (l : List ℕ) :
    SwapClear.prod (X : K[X]) 1 l =
      X * (l.map (fun m : ℕ => (((m : K[X]) * X)^2 - 1))).prod := by
  induction l with
  | nil => simp [SwapClear.prod]
  | cons m l ih =>
    rw [SwapClear.prod, ih, List.map_cons, List.prod_cons, nsmul_eq_mul, Nat.cast_pow]
    ring

theorem poly (g : ℕ) :
    Swap17671.F K g = SwapClear.prod (X : K[X]) 1 (SwapClear.indices g) := by
  have hd : (SwapClear.indices g).Nodup :=
    List.nodup_reverse.mpr (List.nodup_range.sublist (List.drop_sublist 2 (List.range (2*g+1))))
  rw [Swap17671.F, ← indices_set, List.prod_toFinset _ hd, poly_list]

theorem matrix_aeval (g : ℕ) :
    coords e K (aeval (op E K) (Swap17671.F K g)) =
      SwapClear.F (SwapNumerator.S E e K) g := by
  rw [poly, SwapClear.F]
  let f : K[X] →ₐ[K] SwapClear.Mat n K := (coords e K).toAlgHom.comp (aeval (op E K))
  change f.toRingHom (SwapClear.prod (X : K[X]) 1 (SwapClear.indices g)) = _
  rw [SwapClear.prod_map, map_one]
  have hx : f.toRingHom X = SwapNumerator.S E e K := by
    change coords e K (aeval (op E K) (X : K[X])) = _
    rw [aeval_X, matrix_op]
  rw [hx]

theorem reduce (D ℓ g : ℕ) (L : Type*) [Field L] [CharP L ℓ]
    (hpos : 0 < (G E).det.natAbs) (hbound : (G E).det.natAbs ≤ D) (hlt : D < ℓ)
    (hq : aeval (op E ℚ) (Swap17671.F ℚ g) = 0) :
    (∀ i j, (rep E ℚ i * dual E ℚ j).trace = if i = j then 1 else 0) ∧
    (∀ i j, (rep E L i * dual E L j).trace = if i = j then 1 else 0) ∧
    SwapNumerator.S E e ℚ = ((G E).det : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix (T E e) ∧
    SwapNumerator.S E e L = ((G E).det : L)⁻¹ • (Int.castRingHom L).mapMatrix (T E e) ∧
    aeval (op E L) (Swap17671.F L g) = 0 := by
  have hm : SwapClear.F (SwapNumerator.S E e ℚ) g = 0 := by
    rw [← matrix_aeval, hq, map_zero]
  obtain ⟨ha, hb, hc, hd, he⟩ := reduce_actual E e D ℓ g L hpos hbound hlt hm
  refine ⟨ha, hb, hc, hd, (coords e L).injective ?_⟩
  rw [matrix_aeval, he, map_zero]

end
end Q473.CE74.SwapEval1939
