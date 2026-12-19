import Q473Plus.Effect.TargetScan
namespace Q473Plus.Effect
open scoped Pointwise
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {a b c l : ℕ}

theorem target_mem (s H T : (S × (∀ j, A j))) (hs : s ∈ tupleSpace A h t (-1,a))
    (hh : H ∈ tupleSpace A h t (1,0)) (ht : T ∈ tupleSpace A h t (b,-1)) :
    s * (H * T^a) ∈ tupleSpace A h t (((b*a : ℕ) : ℤ),0) := by
  have p := section_product _ (tuple_one A h t) (tuple_mul A h t)
    (Finset.univ : Finset (Fin a)) (fun _ => T) (b,-1) (fun _ => ht)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at p
  have e := tuple_mul A h t _ _ (Submodule.mul_mem_mul hs
    (tuple_mul A h t _ _ (Submodule.mul_mem_mul hh p)))
  rw [show ((-1:ℤ),(a:ℤ)) + ((1,0) + a • ((b:ℤ),(-1:ℤ))) = (((b*a : ℕ):ℤ),0) by
    ext <;> simp; ring] at e
  exact e

theorem target_lift (H : Fin l → (S × (∀ j, A j))) (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (s T : (S × (∀ j, A j))) (hs : s ∈ tupleSpace A h t (-1,a))
    (ht : T ∈ tupleSpace A h t (b,-1)) (i q : Fin l)
    (U : (Fin a → Fin (b+c) → Fin l) → K)
    (eq : ∑ w, U w • (∏ k, ∏ u, (H (w k u)).1) = s.1 * ((H i).1 * (T.1 * (H q).1^c)^a)) :
    ∑ w, U w • (∏ k, ∏ u, H (w k u)) = s * (H i * (T * H q^c)^a) := by
  have pw := section_product _ (tuple_one A h t) (tuple_mul A h t)
    (Finset.univ : Finset (Fin c)) (fun _ => H q) (1,0) (fun _ => hh q)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at pw
  have pt : T * H q^c ∈ tupleSpace A h t (((b+c : ℕ):ℤ),-1) := by
    simpa [Prod.mk_add_mk] using tuple_mul A h t _ _ (Submodule.mul_mem_mul ht pw)
  apply tuple_injective A h t _ _ (target_mem A h t _ _ _ hs (hh i) pt)
  · let g := AlgHom.fst K S (∀ j, A j)
    change g _ = g _
    simp only [map_sum,map_smul,map_prod,map_mul,map_pow]
    exact eq
  · apply Submodule.sum_mem
    intro w _
    apply Submodule.smul_mem
    have hw := section_product _ (tuple_one A h t) (tuple_mul A h t) Finset.univ
      (fun k => ∏ u, H (w k u)) (((b+c : ℕ):ℤ),0) (fun k => by
        simpa using section_product _ (tuple_one A h t) (tuple_mul A h t)
          Finset.univ (fun u => H (w k u)) (1,0) (fun u => hh _))
    simpa [mul_comm] using hw
end Q473Plus.Effect
