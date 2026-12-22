import Q473Plus.Effect.AtlasEquation
namespace Q473Plus.Effect
open Atlas
variable {K R L : Type} [Field K] [CommRing R] [Algebra K R] [Field L] [Algebra K L] {l : ℕ}

def patchDegree : Formula K (Fin l) → ℕ
  | .coeff _ => 0
  | .var _ => 1
  | .add a b | .sub a b | .mul a b => patchDegree a + patchDegree b

def patchForm (H : Fin l → R) (q : Fin l) : Formula K (Fin l) → R
  | .coeff a => algebraMap K R a
  | .var i => H i
  | .add a b => patchForm H q a * H q ^ patchDegree b + patchForm H q b * H q ^ patchDegree a
  | .sub a b => patchForm H q a * H q ^ patchDegree b - patchForm H q b * H q ^ patchDegree a
  | .mul a b => patchForm H q a * patchForm H q b

theorem patch_value (H : Fin l → R) (q : Fin l) (v : R →ₐ[K] L) (hn : v (H q) ≠ 0)
    (p : Formula K (Fin l)) :
    v (patchForm H q p) =
      chartExpression (fun i => v (H i) / v (H q)) p * v (H q)^patchDegree p := by
  induction p with
  | coeff a => simp [patchForm,chartExpression,patchDegree]
  | var i => simp [patchForm,chartExpression,patchDegree,hn]
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    simp only [patchForm,map_add,map_sub,map_mul,map_pow,ha,hb,chartExpression,patchDegree,pow_add]
    ring

variable {S J : Type} [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))

theorem patch_mul {d e : ℕ} {s u : S × (∀ j, A j)}
    (hs : s ∈ tupleSpace A h t (d,0)) (hu : u ∈ tupleSpace A h t (e,0)) :
    s*u ∈ tupleSpace A h t (((d+e : ℕ):ℤ),0) := by
  simpa [Prod.mk_add_mk] using tuple_mul A h t _ _ (Submodule.mul_mem_mul hs hu)

theorem patch_mem (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (q : Fin l)
    (p : Formula K (Fin l)) : patchForm H q p ∈ tupleSpace A h t (patchDegree p,0) := by
  have hp (n : ℕ) : H q ^ n ∈ tupleSpace A h t (n,0) := by
    simpa using section_product _ (tuple_one A h t) (tuple_mul A h t)
      (Finset.univ : Finset (Fin n)) (fun _ => H q) (1,0) (fun _ => hh q)
  induction p with
  | coeff a =>
    simpa [patchForm,patchDegree,Algebra.smul_def] using
      (tupleSpace A h t (0,0)).smul_mem a (tuple_one A h t)
  | var i => simpa [patchForm,patchDegree] using hh i
  | mul a b ha hb => exact patch_mul A h t ha hb
  | add a b ha hb =>
    apply Submodule.add_mem _ (patch_mul A h t ha (hp (patchDegree b)))
    simpa only [patchDegree,add_comm] using patch_mul A h t hb (hp (patchDegree a))
  | sub a b ha hb =>
    apply Submodule.sub_mem _ (patch_mul A h t ha (hp (patchDegree b)))
    simpa only [patchDegree,add_comm] using patch_mul A h t hb (hp (patchDegree a))
end Q473Plus.Effect
