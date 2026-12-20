import Lattices473Both
import TowerEnd24Cube

namespace Q473Plus.Effect.RankTables
open Matrix Module MulOpposite
open scoped TensorProduct

variable {k r n : ℕ} {R : Type} [Ring R]

private theorem audit08_extend
    (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ i j, b i * b j = ∑ t, c i t j • b t)
    {L : Type*} [AddCommGroup L] [Module R L]
    {h : ∃ m, UnitSearch.test c m = true} {A : Finset (Actions k r)}
    {Y : Actions k r} (hy : Y ∈ retained c h A)
    (E : L ≃+ (Fin r → ℤ)) (he : ∀ i x, E (b i • x) = Y i *ᵥ E x) :
    ∃ f : R →+* Matrix (Fin r) (Fin r) ℤ,
      (∀ i, f (b i) = Y i) ∧ ∀ a x, E (a • x) = f a *ᵥ E x := by
  obtain ⟨f,hf⟩ := retained_sound b c hc h A Y hy
  refine ⟨f,hf,?_⟩
  intro a x
  have act (v : Fin k → ℤ) :
      E ((∑ i, v i • b i) • x) = f (∑ i, v i • b i) *ᵥ E x := by
    rw [Finset.sum_smul, map_sum, map_sum, Matrix.sum_mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_assoc, map_zsmul, map_zsmul, Matrix.smul_mulVec, hf, he]
  have hs : ∑ i, b.repr a i • b i = a := b.sum_repr a
  simpa only [hs] using act (fun i => b.repr a i)

theorem audit08_left (cube : coordinateCubeMinima24)
    [IsSemisimpleRing (ℚ ⊗[ℤ] R)]
    (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ i j, b i * b j = ∑ t, c i t j • b t)
    (hr : r ≤ n) (L : Type*) [AddCommGroup L] [Module R L]
    (hL : Nonempty (L ≃+ (Fin r → ℤ))) :
    ∃ A : Finset (Actions k r), ActionBlock.block A ∈ latticeList c n ∧
      ∃ Y ∈ retained c (UnitSearch.terminates b c hc) A, ∃ E : L ≃+ (Fin r → ℤ),
      ∃ f : R →+* Matrix (Fin r) (Fin r) ℤ,
        (∀ i, f (b i) = Y i) ∧ ∀ a x, E (a • x) = f a *ᵥ E x := by
  obtain ⟨A,ha,Y,hy,E,he⟩ :=
    retained_lattices (towerEnd24_cube_reference cube) b c hc hr L hL
  exact ⟨A,ha,Y,hy,E,audit08_extend b c hc hy E he⟩

theorem audit08_right (cube : coordinateCubeMinima24)
    [IsSemisimpleRing (ℚ ⊗[ℤ] R)]
    (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ i j, b i * b j = ∑ t, c i t j • b t)
    (hr : r ≤ n) (L : Type*) [AddCommGroup L] [Module Rᵐᵒᵖ L]
    (hL : Nonempty (L ≃+ (Fin r → ℤ))) :
    ∃ h : ∃ m, UnitSearch.test (oppositeLatticeTable c) m = true,
    ∃ A : Finset (Actions k r), ActionBlock.block A ∈ latticeList (oppositeLatticeTable c) n ∧
      ∃ Y ∈ retained (oppositeLatticeTable c) h A, ∃ E : L ≃+ (Fin r → ℤ),
      ∃ f : Rᵐᵒᵖ →+* Matrix (Fin r) (Fin r) ℤ,
        (∀ i, f (op (b i)) = Y i) ∧ ∀ a x, E (a • x) = f a *ᵥ E x := by
  obtain ⟨h,A,ha,Y,hy,E,he⟩ :=
    retained_right_lattices (towerEnd24_cube_reference cube) b c hc hr L hL
  let B := b.map (opLinearEquiv ℤ)
  have eq (i : Fin k) : B i = op (b i) := by simp [B]
  have mult (j i : Fin k) : B j * B i = ∑ t, oppositeLatticeTable c j t i • B t := by
    apply unop_injective
    simpa [eq,oppositeLatticeTable,-zsmul_eq_mul] using hc i j
  refine ⟨h,A,ha,Y,hy,E,?_⟩
  simpa only [eq] using audit08_extend B _ mult hy E (by simpa only [eq] using he)

end Q473Plus.Effect.RankTables
