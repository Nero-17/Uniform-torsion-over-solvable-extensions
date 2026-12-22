import Q473Plus.Effect.HomogenizePatch
namespace Q473Plus.Effect
open scoped Pointwise
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {l m : ℕ}
    (H : Fin l → S × (∀ j, A j))

def patchEquation [DecidableEq S] [Encodable K]
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (q : Fin l) (hn : (H q).1 ≠ 0)
    (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (m,0)) (nz : s.1 ≠ 0)
    (reg : s.1 / (H q).1 ^ m ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1)) :
    Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, tupleEval A j v (projectiveCut A H C) ≠ 0 → v (s.2 j) ≠ 0} := by
  let coeff := fun (k r : ℕ) => (Encodable.decode (α := (Fin (m+k) → Fin l) → K) r).getD 0
  let check := fun p : ℕ × ℕ => decide (∑ w, coeff p.1 p.2 w • ∏ i, (H (w i)).1 =
    s.1 * (H q).1 ^ p.1)
  have hit : ∃ p, check p = true := by
    let V := Submodule.span K (Set.range fun i => (H i).1)
    have sub : Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1) ≤
        Algebra.adjoin K ((fun z => z / (H q).1) '' (V : Set S)) := by
      apply Algebra.adjoin_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    obtain ⟨k,hk⟩ := (homogeneous_clearing V (Submodule.subset_span ⟨q,rfl⟩) hn _ _ (sub reg)).exists
    unfold V at hk
    rw [Submodule.span_pow,← word_range,← Fintype.range_linearCombination] at hk
    obtain ⟨C,hC⟩ := LinearMap.mem_range.mp hk
    refine ⟨(k,Encodable.encode C),?_⟩
    simp only [check,coeff,Encodable.encodek,Option.getD_some,decide_eq_true_eq]
    exact hC
  let sol := certificate Nat.unpair (fun ⟨i,k⟩ => ⟨Nat.pair i k,Nat.unpair_pair i k⟩) check hit
  let k := sol.val.1
  let C := coeff k sol.val.2
  have eq : ∑ w, C w • ∏ i, (H (w i)).1 = s.1 * (H q).1 ^ k := of_decide_eq_true sol.property
  refine ⟨m+k,C,eq.symm ▸ mul_ne_zero nz (pow_ne_zero k hn),?_⟩
  have hp := section_product _ (tuple_one A h t) (tuple_mul A h t)
    (Finset.univ : Finset (Fin k)) (fun _ => H q) (1,0) (fun _ => hh q)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
  have e : projectiveCut A H C = s * H q ^ k := by
    apply tuple_injective A h t _ (projectiveCut_mem A h t H hh C)
    · simpa [Prod.mk_add_mk] using tuple_mul A h t _ _ (Submodule.mul_mem_mul hs hp)
    simp only [projectiveCut,map_sum,map_smul,map_prod,map_mul,map_pow]
    exact eq
  intro j v hv bad
  rw [e,map_mul,show tupleEval A j v s = 0 from bad,zero_mul] at hv
  exact hv rfl

def patchCut [DecidableEq S] [Encodable K]
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (q : Fin l) (hn : (H q).1 ≠ 0)
    (p : Atlas.Formula K (Fin l))
    (nz : chartExpression (fun i => (H i).1 / (H q).1) p ≠ 0)
    (reg : ∀ n : ℕ, ∀ y ∈ chartSpace A h t (n,0), y / (H q).1 ^ n ∈
      Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1)) :
    Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, tupleEval A j v (projectiveCut A H C) ≠ 0 →
        v ((H q).2 j) ≠ 0 ∧ chartExpression (fun i => v ((H i).2 j) / v ((H q).2 j)) p ≠ 0} := by
  let s := patchForm H q p * H q
  have hs := patch_mul A h t (e := 1) (patch_mem A h t H hh q p) (by simpa using hh q)
  have ns : s.1 ≠ 0 := by
    change (AlgHom.fst K S (∀ j, A j)) (patchForm H q p * H q) ≠ 0
    rw [map_mul,patch_value H q _ hn]
    exact mul_ne_zero (mul_ne_zero nz (pow_ne_zero _ hn)) hn
  obtain ⟨d,C,nC,hC⟩ := patchEquation A h t H hh q hn s hs ns (reg _ _ (by
    rw [← tuple_generic]
    exact ⟨s,hs,rfl⟩))
  refine ⟨d,C,nC,?_⟩
  intro j v hv
  have n : tupleEval A j v (patchForm H q p * H q) ≠ 0 := hC j v hv
  rw [map_mul,mul_ne_zero_iff] at n
  have ne := n.1
  rw [patch_value H q _ n.2,mul_ne_zero_iff] at ne
  exact ⟨n.2,ne.1⟩
end Q473Plus.Effect
