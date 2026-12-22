import Q473Plus.Effect.RegularCoordinates
import Q473Plus.Effect.ValuationRestriction
import Q473Plus.Effect.TensorBasisChange
import Q473Plus.Effect.DifferentialTensor
namespace Q473Plus.Effect.Degree
open UniformBombieriLang.BirationalTypes Module KaehlerDifferential exteriorPower PiTensorProduct TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}

noncomputable def alternated (k : Type) [Field k] [Algebra k K] (x : Fin n → K) :=
  toTensorPower K _ n (ιMulti K n (fun j => D k K (x j)))

noncomputable def tensorWord (k : Type) [Field k] [Algebra k K] (m : ℕ) (x : Fin n → K) :=
  PiTensorProduct.tprod K (fun _ : Fin m => alternated k x)

def regularTensor (k : Type) [Field k] [Algebra k K] (m : ℕ) (x : Fin n → K) (c : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ t : k, algebraMap k K t ∈ O) →
    ∃ (a : O) (u : Fin n → O),
      c • tensorWord k m x = (a : K) • tensorWord k m (fun j => (u j : K))

theorem projection_regular (F : IntermediateField k K)
    (z : Fin n → F) (d : Fin n → Derivation k F F)
    (hd : Matrix.of (fun i j => d i (z j)) = 1)
    (b : Basis (Fin n) F (KaehlerDifferential k F))
    (hb : ∀ i, D k F (z i) = b i) {g : F} (reg : Regular d m g) :
    regularTensor k m (fun j => (z j : K)) (g : K) := by
  intro O hO hc
  let P := O.comap F.val.toRingHom
  have constants (t : k) : algebraMap k F t ∈ P := by
    change F.val (algebraMap k F t) ∈ O
    rw [F.val.commutes]
    exact hc t
  obtain ⟨a,u,ha⟩ := regular_coordinates z d hd b hb reg P (valuation_restriction F O) constants
  refine ⟨⟨F.val a.val, a.property⟩,fun j => ⟨F.val (u j).val,(u j).property⟩,?_⟩
  let det := (Matrix.of fun i j => b.repr (D k F (u j)) i).det
  have he : alternated k (fun j => F.val (u j).val) =
      F.val det • alternated k (fun j => (z j : K)) := by
    have q := tensor_basis_change (L := K) b (fun j => (u j).val)
    simp only [← hb, KaehlerDifferential.map_D] at q
    exact q
  have pow : tensorWord k m (fun j => F.val (u j).val) =
      (F.val det)^m • tensorWord k m (fun j => (z j : K)) := by
    unfold tensorWord
    simp only [he]
    rw [MultilinearMap.map_smul_univ]
    simp
  change F.val g • _ = F.val a.val • tensorWord k m (fun j => F.val (u j).val)
  rw [pow,ha,map_mul,map_pow,mul_smul]


set_option maxHeartbeats 600000 in
theorem projection_system [CharZero k] (F : IntermediateField k K) (h : GeneralType k F) :
    ∃ (n m : ℕ) (z : Fin n → F) (g : K), IsTranscendenceBasis k z ∧ 0 < m ∧
      g • tensorWord k m (fun j => (z j : K)) ≠ 0 ∧
      regularTensor k m (fun j => (z j : K)) g ∧
      ∀ i, regularTensor k m (fun j => (z j : K)) (g * (z i : K)) := by
  obtain ⟨_,n,z,d,m,g,hz,hd,hm,hg,reg,regs⟩ := h
  obtain ⟨b,hb⟩ := Atlas.differential_basis hz
  refine ⟨n,m,z,g,hz,hm,?_,projection_regular F z d hd b hb reg,fun i => ?_⟩
  · apply smul_ne_zero (show (g : K) ≠ 0 from (map_ne_zero_iff F.val F.val.injective).mpr hg)
    apply product_tensor_ne
    intro i
    have hn := differential_tensor_ne (L := K) b
    simp only [← hb, KaehlerDifferential.map_D] at hn
    exact hn
  · simpa only [IntermediateField.coe_mul] using projection_regular F z d hd b hb (regs i)
end Q473Plus.Effect.Degree
