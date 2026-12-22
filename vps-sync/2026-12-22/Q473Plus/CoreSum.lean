import Q473Plus.CompactTheorem
namespace Q473Plus
open Exact Module
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {N S : Type} [Fintype N] [DecidableEq N] [Fintype S]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])) [CompactSpace H]
    (W : S → Submodule ℚ_[p] (N → ℚ_[p]))
    (simple : ∀ s, simpleUnder (rationalAction H) ⊤ (W s))
set_option maxHeartbeats 1200000
theorem core_sum_rank
    (e : (N → ℚ_[p]) ≃ₗ[ℚ_[p]] (∀ s, W s))
    (comm : ∀ g x s, (e (rationalAction H g x) s).val = rationalAction H g (e x s).val) :
    finrank ℚ_[p] (coreSpace H) =
      ∑ s : {s // Group.IsSolvable (residualImage H (W s) (simple s).2.1)},
        finrank ℚ_[p] (W s.val) := by
  classical
  let good := fun s => Group.IsSolvable (residualImage H (W s) (simple s).2.1)
  have van (x : coreSpace H) (s : S) (hs : ¬ good s) : e x.val s = 0 := by
    by_contra hn
    have mem : (e x.val s).val ∈ W s ⊓ coreSpace H :=
      ⟨(e x.val s).property, fun g hg => (comm g x.val s).symm.trans
        (congrArg (fun z => (e z s).val) (x.property g hg))⟩
    have nz : W s ⊓ coreSpace H ≠ ⊥ := by
      intro he
      rw [he] at mem
      exact hn (Subtype.ext (show (e x.val s).val = 0 from mem))
    have stable : stableUnder (rationalAction H) ⊤ (W s ⊓ coreSpace H) := by
      rintro g hg _ ⟨z,hz,rfl⟩
      exact ⟨(simple s).2.1 g hg ⟨z,hz.1,rfl⟩,core_stable H g hg ⟨z,hz.2,rfl⟩⟩
    have le : W s ≤ coreSpace H :=
      ((simple s).2.2 _ inf_le_left nz stable).trans inf_le_right
    exact hs ((constituent_solvable H (W s) (simple s).2.1).mp
      (fun g hg _ hx => le hx g hg))
  let f : coreSpace H →ₗ[ℚ_[p]] (∀ s : {s // good s}, W s.val) :=
    { toFun := fun x s => e x.val s.val
      map_add' := by intros; ext s; simp
      map_smul' := by intros; ext s; simp }
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    funext s
    by_cases hs : good s
    · exact congrFun h ⟨s,hs⟩
    · rw [van x s hs,van y s hs]
  have sur : Function.Surjective f := by
    intro y
    let z : ∀ s, W s := fun s => if h : good s then y ⟨s,h⟩ else 0
    have mem : e.symm z ∈ coreSpace H := by
      intro g hg
      apply e.injective
      funext s
      apply Subtype.ext
      rw [comm,e.apply_symm_apply]
      by_cases h : good s
      · exact (constituent_solvable H (W s) (simple s).2.1).mpr h g hg _ (z s).property
      · simp [z,h]
    refine ⟨⟨e.symm z,mem⟩,?_⟩
    funext s
    change e (e.symm z) s.val = y s
    simp [z,s.property]
  rw [(LinearEquiv.ofBijective f ⟨inj,sur⟩).finrank_eq, Module.finrank_pi_fintype]
end Q473Plus



