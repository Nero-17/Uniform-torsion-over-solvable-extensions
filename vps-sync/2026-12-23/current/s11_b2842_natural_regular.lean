import s11_b2842_dmap
import s11_b2842_wmap
import s11_b2842_tmap
import s11_b2842_1_pair_b

noncomputable section
namespace Q473.Natural2842
open DifferentialExpansion2842

variable {k A K : Type*} [Field k] [CommRing A] [Field K]
  [Algebra k A] [Algebra k K]

def gen (k A : Type*) [Field k] [CommRing A] [Algebra k A] (n m : ℕ)
    (v : Fin m → Fin n → A) : TensorPower A m (Forms k A n) :=
  PiTensorProduct.tprod A (s := fun _ : Fin m => Forms k A n)
    (fun i => basic k A n (v i))

variable (f : A →ₐ[k] K) (n m : ℕ)

def Formula (F : TensorPower A m (Forms k A n) →ₛₗ[f.toRingHom]
    TensorPower K m (Forms k K n)) : Prop :=
  ∀ v, F (gen k A n m v) = gen k K n m (fun e i => f (v e i))

theorem natural_regular (S : ValuationSubring K) (hf : ∀ a, f a ∈ S) :
    (∃ F : TensorPower A m (Forms k A n) →ₛₗ[f.toRingHom]
        TensorPower K m (Forms k K n), Formula f n m F ∧
      ∀ ξ, ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K),
        (∀ a, c a ∈ S) ∧ (∀ a e i, z a e i ∈ S) ∧
        F ξ = ∑ a, c a • (PiTensorProduct.tprod K
          (s := fun _ : Fin m => Forms k K n) (fun e => exteriorPower.ιMulti K n
            (fun i => KaehlerDifferential.D k K (z a e i))) :
              TensorPower K m (Forms k K n))) ∧
    ∀ F G, Formula f n m F → Formula f n m G → F = G := by
  classical
  constructor
  · obtain ⟨d, hd⟩ := CE74.dmap2842 f
    obtain ⟨F, ht, _⟩ := TMap2842.tensor_semilinear f.toRingHom
      (Exterior2842.wmap d n) m
    have hF : Formula f n m F := by
      intro v
      unfold gen
      rw [ht]
      have hw (e : Fin m) : Exterior2842.wmap d n (basic k A n (v e)) =
          basic k K n (fun i => f (v e i)) := by
        unfold basic
        rw [Exterior2842.wmap_ιMulti]
        exact congrArg (fun u : Fin n → KaehlerDifferential k K =>
          exteriorPower.ιMulti K n u) (funext fun i => hd (v e i))
      exact congrArg (fun u : Fin m → Forms k K n =>
        PiTensorProduct.tprod K (s := fun _ : Fin m => Forms k K n) u) (funext hw)
    refine ⟨F, hF, ?_⟩
    intro ξ
    obtain ⟨b, hb⟩ := expansion k A n m ξ
    let t := Fintype.card b.support
    let q : Fin t ≃ ↥b.support := (Fintype.equivFin _).symm
    refine ⟨t, fun a => f (b (q a).val), fun a e i => f ((q a).val e i),
      fun _ => hf _, fun _ _ _ => hf _, ?_⟩
    rw [← hb, Finsupp.sum, map_sum]
    symm
    refine Finset.sum_bij (fun a _ => (q a).val) (fun a _ => (q a).property)
      (fun a _ b' _ h => q.injective (Subtype.ext h)) ?_ ?_
    · intro v hv
      exact ⟨q.symm ⟨v, hv⟩, Finset.mem_univ _, by simp⟩
    · intro a _
      rw [map_smulₛₗ]
      exact congrArg (fun y => f (b (q a).val) • y) (hF (q a).val).symm
  · intro F G hF hG
    apply LinearMap.ext
    intro ξ
    obtain ⟨b, hb⟩ := expansion k A n m ξ
    rw [← hb, Finsupp.sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [map_smulₛₗ, map_smulₛₗ]
    exact congrArg (fun y => f (b v) • y) ((hF v).trans (hG v).symm)

end Q473.Natural2842
