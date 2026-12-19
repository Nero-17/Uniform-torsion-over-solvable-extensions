import Mathlib

namespace Q473Plus.Effect.Atlas
open MvPolynomial

def exponentCode (n d : ℕ) : Fin ((d+1)^n) ≃ (Fin n → Fin (d+1)) :=
  finFunctionFinEquiv.symm

def exponentTuple (n d : ℕ) (i : Fin ((d+1)^n)) : Fin n → ℕ :=
  fun t => (exponentCode n d i t).val

noncomputable def exponentVector (n d : ℕ) (i : Fin ((d+1)^n)) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ (exponentTuple n d i) (by simp)

def exponentList (n d : ℕ) : List (Fin n → ℕ) :=
  ((List.finRange ((d+1)^n)).map (exponentTuple n d)).filter fun a => ∑ t, a t ≤ d

theorem exponentTuple_injective (n d : ℕ) : Function.Injective (exponentTuple n d) := by
  intro i j h
  exact (exponentCode n d).injective (funext fun t => Fin.ext (congrFun h t))

theorem exponentVector_injective (n d : ℕ) : Function.Injective (exponentVector n d) := by
  intro i j h
  apply exponentTuple_injective n d
  exact congrArg (fun f : Fin n →₀ ℕ => ⇑f) h

theorem exponentList_nodup (n d : ℕ) : (exponentList n d).Nodup :=
  ((List.nodup_finRange _).map (exponentTuple_injective n d)).filter _

theorem exponentTuple_exists {n d : ℕ} (a : Fin n → ℕ) (h : ∑ t, a t ≤ d) :
    ∃ i, exponentTuple n d i = a := by
  let b : Fin n → Fin (d+1) := fun t => ⟨a t,Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans h)⟩
  refine ⟨(exponentCode n d).symm b,?_⟩
  funext t
  simp [exponentTuple,b]

theorem mem_exponentList {n d : ℕ} (a : Fin n → ℕ) :
    a ∈ exponentList n d ↔ ∑ t, a t ≤ d := by
  simp only [exponentList,List.mem_filter,List.mem_map,List.mem_finRange,true_and,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨exponentTuple_exists a h,h⟩⟩

theorem bounded_expansion {n d : ℕ} {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin n) K) (h : p.totalDegree ≤ d) :
    p = ∑ i : Fin ((d+1)^n), monomial (exponentVector n d i) (p.coeff (exponentVector n d i)) := by
  have sub : p.support ⊆ Finset.univ.image (exponentVector n d) := by
    intro a ha
    have hm := (le_totalDegree ha).trans h
    rw [Finsupp.sum_fintype _ _ (by simp)] at hm
    obtain ⟨i,hi⟩ := exponentTuple_exists a hm
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Finsupp.ext fun t => congrFun hi t⟩
  refine p.as_sum.trans ((Finset.sum_subset sub ?_).trans
    (Finset.sum_image (exponentVector_injective n d).injOn))
  intro a _ ha
  simp only [MvPolynomial.mem_support_iff,not_not] at ha
  rw [ha,map_zero]

theorem bounded_list_expansion {n d : ℕ} {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin n) K) (h : p.totalDegree ≤ d) :
    p = ((exponentList n d).map fun a =>
      monomial (Finsupp.equivFunOnFinite.symm a) (p.coeff (Finsupp.equivFunOnFinite.symm a))).sum := by
  classical
  have sub : p.support ⊆ (exponentList n d).toFinset.image Finsupp.equivFunOnFinite.symm := by
    intro a ha
    have hm := (le_totalDegree ha).trans h
    rw [Finsupp.sum_fintype _ _ (by simp)] at hm
    exact Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite a,
      List.mem_toFinset.mpr ((mem_exponentList _).mpr hm),Equiv.symm_apply_apply _ _⟩
  rw [← List.sum_toFinset _ (exponentList_nodup n d)]
  refine p.as_sum.trans ((Finset.sum_subset sub ?_).trans
    (Finset.sum_image Finsupp.equivFunOnFinite.symm.injective.injOn))
  intro a _ ha
  simp only [MvPolynomial.mem_support_iff,not_not] at ha
  rw [ha,map_zero]

end Q473Plus.Effect.Atlas
