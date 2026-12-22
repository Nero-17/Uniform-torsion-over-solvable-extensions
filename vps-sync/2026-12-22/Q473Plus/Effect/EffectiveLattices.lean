import Q473Plus.Effect.SemisimpleTrace
import Q473Plus.Effect.CubeVolume
namespace Q473Plus.Effect.RankTables
open Matrix Module
open scoped TensorProduct
variable {k : ℕ} {R : Type} [Ring R]

def latticeList (c : ProductTable k) (n : ℕ) : List ActionLists.Block :=
  if h : (tableTrace c).det.natAbs = 0 then [] else
    letI : NeZero (tableTrace c).det.natAbs := ⟨h⟩
    blocks k (tableBound c) (tableTrace c).det.natAbs n

theorem latticeList_complete (cube : CubeMinimaReference)
    (b : Basis (Fin k) ℤ R)
    (sandwich : ∀ x : R, ∃ (y : R) (m : ℕ), 0 < m ∧ x*y*x = m • x)
    (c : ProductTable k) (hc : ∀ j i, b j * b i = ∑ t, c j t i • b t)
    {n r : ℕ} (hr : r ≤ n) (L : Type*) [AddCommGroup L] [Module R L]
    (hL : Nonempty (L ≃+ (Fin r → ℤ))) :
    ∃ A : Finset (Actions k r), ActionBlock.block A ∈ latticeList c n ∧
      ∃ Y ∈ (ActionBlock.block A).actions, ∃ E : L ≃+ (Fin r → ℤ),
        ∀ i x, E (b i • x) = Y i *ᵥ E x := by
  let _ : Module.Free ℤ R := Module.Free.of_basis b
  let ρ := Algebra.leftMulMatrix b
  have hρ (j : Fin k) : ρ (b j) = Matrix.of (c j) := by
    ext u i
    unfold ρ
    rw [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
    change b.repr (b j * b i) u = c j u i
    rw [hc]
    simp [-zsmul_eq_mul,Finsupp.single_apply]
  let tr : R →+ ℤ := (Matrix.traceAddMonoidHom (Fin k) ℤ).comp ρ.toRingHom.toAddMonoidHom
  have cyclic (x y : R) : tr (x*y) = tr (y*x) := by
    change (ρ (x*y)).trace = (ρ (y*x)).trace
    rw [map_mul,map_mul,Matrix.trace_mul_comm]
  have reg (j : Fin k) : tr (b j) = ∑ i, c j i i := by
    change (ρ (b j)).trace = _
    rw [hρ]
    rfl
  have gram : TraceDual.gram b tr = tableTrace c := by
    ext i j
    change (ρ (b i * b j)).trace = (Matrix.of (c i) * Matrix.of (c j)).trace
    rw [map_mul,hρ,hρ]
  have expan (x : R) : ∃ v : Fin k → ℤ, x = ∑ i, v i • b i :=
    ⟨_, (b.sum_repr x).symm⟩
  have nz : (tableTrace c).det ≠ 0 := by
    intro h
    obtain ⟨v,hv,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let x : R := ∑ i, v i • b i
    have van (i : Fin k) : tr (b i * x) = 0 := by
      rw [← gram] at ker
      simpa only [x,Finset.mul_sum,mul_smul_comm,map_sum,map_zsmul,smul_eq_mul,
        Matrix.mulVec,dotProduct,TraceDual.gram,Matrix.of_apply,Pi.zero_apply,mul_comm] using
        congrFun ker i
    obtain ⟨y,m,hm,eq⟩ := sandwich x
    have ht : tr (x*y) = 0 := by
      rw [cyclic]
      obtain ⟨d,hd⟩ := expan y
      rw [hd,Finset.sum_mul]
      simp only [smul_mul_assoc,map_sum,map_zsmul,van,smul_zero,Finset.sum_const_zero]
    have hp : ρ (x*y) * ρ (x*y) = m • ρ (x*y) := by
      rw [← map_mul,← mul_assoc,eq,smul_mul_assoc,map_nsmul]
    have hz := trace_scaled_projection _ m hm hp ht
    have hxy : x*y = 0 := Algebra.leftMulMatrix_injective b (hz.trans (map_zero ρ).symm)
    rw [hxy,zero_mul,← natCast_zsmul] at eq
    have hx : x = 0 := (smul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast hm.ne')
    apply hv
    funext i
    have hvi := congrArg (fun z => b.repr z i) hx
    simpa [x,-zsmul_eq_mul,Finsupp.single_apply] using hvi
  have hnz : (tableTrace c).det.natAbs ≠ 0 := by simp [nz]
  let _ : NeZero (tableTrace c).det.natAbs := ⟨hnz⟩
  obtain ⟨Y,hY,E,hE⟩ := cover b tr expan cyclic (tableTrace c).det.natAbs
    (by rw [gram]) c hc reg (tableBound c) (by unfold tableBound; omega)
    (fun s T _ _ hT => hT.elim fun e => metric_branch b expan c hc (volume_of_cube cube k s) e)
    r r le_rfl L hL
  refine ⟨tables k (tableBound c) (tableTrace c).det.natAbs r r, ?_, Y, ?_, E, hE⟩
  · unfold latticeList
    rw [dite_eq_right hnz]
    exact block_mem _ _ _ hr
  · refine List.mem_map.mpr ⟨ActionBlock.encodeAction Y, ?_, ActionBlock.decode_encode Y⟩
    simp only [Finset.mem_sort]
    exact Finset.mem_image.mpr ⟨Y,hY,rfl⟩

theorem effective_left_lattices (cube : CubeMinimaReference)
    [IsSemisimpleRing (ℚ ⊗[ℤ] R)]
    (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ j i, b j * b i = ∑ t, c j t i • b t)
    {n r : ℕ} (hr : r ≤ n) (L : Type*) [AddCommGroup L] [Module R L]
    (hL : Nonempty (L ≃+ (Fin r → ℤ))) :
    ∃ A : Finset (Actions k r), ActionBlock.block A ∈ latticeList c n ∧
      ∃ Y ∈ (ActionBlock.block A).actions, ∃ E : L ≃+ (Fin r → ℤ),
        ∀ i x, E (b i • x) = Y i *ᵥ E x := by
  let _ : Module.Free ℤ R := Module.Free.of_basis b
  exact latticeList_complete cube b sandwich_order c hc hr L hL
end Q473Plus.Effect.RankTables
