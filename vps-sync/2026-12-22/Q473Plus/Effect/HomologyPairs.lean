import Q473Plus.Effect.EffectiveLattices
import Q473Plus.Effect.GroundTableRegular
import Q473Plus.Effect.ColemanCatalog
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport Matrix
open scoped TensorProduct

/-- The order table stores right multiplication. The homology matrices act on the left. -/
def homologyPairs (rankCap g : ℕ) (catalog : ∀ k, Finset (ProductTable k)) :
    Finset ((Σ k, ProductTable k) × ℕ × ℕ) :=
  (Finset.range (rankCap + 1)).biUnion fun k => (catalog k).biUnion fun c =>
    ((latticeList (fun i t j => c j t i) (2*g)).flatMap fun block =>
      block.actions.map fun Y => ((⟨k,c⟩ : Σ k, ProductTable k),block.rank,ActionBlock.encodeAction Y)).toFinset

set_option maxHeartbeats 1600000 in
theorem homology_pairs {g d rankCap : ℕ} (ss : GroundSemisimplicity)
    (cube : CubeMinimaReference) (catalog : ∀ k, Finset (ProductTable k))
    (j : ProductEntry g d) {k : ℕ} (hk : k ≤ rankCap)
    (D : Coordinates (1 : productOrder j) k) (mem : regularCoefficients D ∈ catalog k)
    (H : Type*) [AddCommGroup H] (ρ : productOrder j →+* Module.End ℤ H)
    (free : Nonempty (H ≃+ (Fin (2*j.variety.dim) → ℤ))) :
    ∃ Y : Actions k (2*j.variety.dim),
      ((⟨k,regularCoefficients D⟩ : Σ m, ProductTable m),2*j.variety.dim,ActionBlock.encodeAction Y) ∈
        homologyPairs rankCap g catalog ∧
      ∃ e : H ≃+ (Fin (2*j.variety.dim) → ℤ), ∀ i x, e (ρ (basisElement D i) x) = Y i *ᵥ e x := by
  let F : IntermediateField j.K (AlgebraicClosure j.K) := ⊥
  let : NumberField F := NumberField.of_module_finite j.K F
  obtain ⟨B⟩ := exists_pullback_model j.variety (baseSpecMap F)
  let t := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    (naturalFieldRingEquiv F B).toIntAlgEquiv
  let : IsSemisimpleRing (ℚ ⊗[ℤ] productOrder j) :=
    t.toRingEquiv.isSemisimpleRing_iff.mp (ss B.variety)
  let e : (Fin k → ℤ) ≃+ productOrder j := {
    toFun := D.decode
    invFun := D.encode
    left_inv := D.roundtrip
    right_inv := fun x => (D.project x).trans (one_mul x)
    map_add' := map_add D.decode }
  let b := (Pi.basisFun ℤ (Fin k)).map e.toIntLinearEquiv
  have eb (i : Fin k) : b i = basisElement D i := by
    rw [show b = _ from rfl,Module.Basis.map_apply,Pi.basisFun_apply]
    rfl
  let : Module (productOrder j) H := Module.compHom H ρ
  obtain ⟨A,hA,Y,hY,E,hE⟩ := effective_left_lattices cube b
    (fun i t j => regularCoefficients D j t i)
    (fun i j => by simp only [eb]; exact regular_multiplication D j i)
    (Nat.mul_le_mul_left 2 j.dimension) H free
  refine ⟨Y, Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
    Finset.mem_biUnion.mpr ⟨_,mem,List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨_,hA,List.mem_map.mpr ⟨_,hY,rfl⟩⟩)⟩⟩,E,?_⟩
  intro i x
  rw [← eb]
  exact hE i x
end Q473Plus.Effect.RankTables
