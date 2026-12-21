import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Polynomial

theorem rationalSelectorSumNative94 {A K : Type*} [Field K]
    (p : Polynomial K) (hp : p ≠ 0) (select : A → K)
    (root : ∀ a, p.IsRoot (select a))
    (finite : ∀ t, p.IsRoot t → Finite {a : A // select a = t}) :
    Finite A ∧ ∃ s : Finset K, s.card ≤ p.natDegree ∧ (∀ t ∈ s, p.IsRoot t) ∧
      Nat.card A = ∑ t ∈ s, Nat.card {a : A // select a = t} := by
  classical
  let s := p.roots.toFinset
  have hs (t : K) : t ∈ s ↔ p.IsRoot t := by
    simp only [s,Multiset.mem_toFinset,Polynomial.mem_roots hp]
  letI : ∀ t : ↥s, Fintype {a : A // select a = t.val} :=
    fun t => @Fintype.ofFinite _ (finite t.val ((hs t.val).mp t.property))
  let e : (Σ t : ↥s, {a : A // select a = t.val}) ≃ A :=
    { toFun := fun x => x.2.val
      invFun := fun a => ⟨⟨select a,(hs _).mpr (root a)⟩,a,rfl⟩
      left_inv := by
        rintro ⟨⟨t,ht⟩,a,ha⟩
        change select a = t at ha
        subst t
        rfl
      right_inv := fun _ => rfl }
  refine ⟨Finite.of_injective e.symm e.symm.injective,s,
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p),
    fun t ht => (hs t).mp ht,?_⟩
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
  rw [← Finset.sum_attach s (fun t => Nat.card {a : A // select a = t})]
  rw [Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro t _
  exact Nat.card_eq_fintype_card.symm

theorem rationalSelectorBoundNative94 {A K : Type*} [Field K]
    (p : Polynomial K) (hp : p ≠ 0) (select : A → K)
    (root : ∀ a, p.IsRoot (select a)) (n : ℕ)
    (fib : ∀ t, p.IsRoot t → Finite {a : A // select a = t} ∧
      Nat.card {a : A // select a = t} ≤ n) :
    Finite A ∧ Nat.card A ≤ p.natDegree * n := by
  obtain ⟨fin,s,hs,hr,eq⟩ := rationalSelectorSumNative94 p hp select root
    (fun t ht => (fib t ht).1)
  refine ⟨fin,?_⟩
  rw [eq]
  calc
    _ ≤ ∑ _t ∈ s, n := Finset.sum_le_sum fun t ht => (fib t (hr t ht)).2
    _ = s.card*n := by simp
    _ ≤ p.natDegree*n := Nat.mul_le_mul_right _ hs

#print axioms rationalSelectorBoundNative94
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

