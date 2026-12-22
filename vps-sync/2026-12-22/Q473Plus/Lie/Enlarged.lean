import Mathlib
namespace Q473Plus.Exact
open Module
theorem enlarged_stable {R V : Type*} [CommRing R] [Nontrivial R] [AddCommGroup V]
    [Module R V] [Free R V] [Module.Finite R V] (a : R) (S : Module.End R V)
    (M : Submodule R V) (N : ℕ) (rank : finrank R V ≤ N)
    (stable : ∀ x ∈ M, a^2 • S x ∈ M) :
    ∃ L : Submodule R V, M ≤ L ∧ (∀ y ∈ L, S y ∈ L) ∧
      ∀ y ∈ L, a^(2*N) • y ∈ M := by
  classical
  let L := Submodule.span R {z | ∃ x ∈ M, ∃ f ∈ Algebra.adjoin R {S}, f x = z}
  refine ⟨L, fun x hx => Submodule.subset_span ⟨x,hx,1,one_mem _,rfl⟩,?_,?_⟩
  · intro y hy
    unfold L at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,hx,f,hf,rfl⟩ := hz
      exact Submodule.subset_span ⟨x,hx,S*f,mul_mem (Algebra.self_mem_adjoin_singleton R S) hf,rfl⟩
    | zero => simp
    | add _ _ _ _ h k => rw [map_add]; exact L.add_mem h k
    | smul c _ _ h => rw [map_smul]; exact L.smul_mem c h
  · have hp (x : V) (hx : x ∈ M) (i : ℕ) : a^(2*i) • (S^i) x ∈ M := by
      induction i with
      | zero => simpa using hx
      | succ i ih =>
        rw [Nat.mul_succ,add_comm,pow_add,mul_smul,pow_succ' S,mul_apply_eq_comp,← map_smul]
        exact stable _ ih
    intro y hy
    unfold L at hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h k => rw [smul_add]; exact M.add_mem h k
    | smul c _ _ h => rw [smul_comm]; exact M.smul_mem c h
    | mem z hz =>
      obtain ⟨x,hx,f,hf,rfl⟩ := hz
      change f ∈ (Algebra.adjoin R {S}).toSubmodule at hf
      rw [← Submodule.span_range_natDegree_eq_adjoin S.charpoly_monic S.aeval_self_charpoly] at hf
      induction hf using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h k => rw [LinearMap.add_apply,smul_add]; exact M.add_mem h k
      | smul c _ _ h => rw [LinearMap.smul_apply,smul_comm]; exact M.smul_mem c h
      | mem z hz =>
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_range,S.charpoly_natDegree] at hi
        rw [← Nat.sub_add_cancel (show 2*i ≤ 2*N by omega),pow_add,mul_smul]
        exact M.smul_mem _ (hp x hx i)
end Q473Plus.Exact
