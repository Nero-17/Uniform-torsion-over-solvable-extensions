import Q473Plus.Lie.SandwichExclude
import Q473.Limit.IsogenyInput
namespace Q473Plus.Lie.Nearby
open Q473.Limit Q473.Rank Matrix
variable {p n r k C : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
noncomputable def curriedLattice (p : ℕ) [Fact p.Prime] (W : AddSubgroup (Fin r → Fin n → ℤ_[p])) :
    Set ↥(padicLattice p (Fin r × Fin n)) :=
  {x | Function.curry ((padicLatticeEquiv p (Fin r × Fin n)).symm x) ∈ W}
theorem sandwich_image (A : σ → Matrix (Fin n) (Fin n) ℤ)
    (W : AddSubgroup (Fin r → Fin n → ℤ_[p]))
    (iso : HasIsogenyData A (curriedLattice p W) k C) :
    ∃ f : Fin r → Fin r → Matrix (Fin n) (Fin n) ℤ_[p],
      (∀ i j, f i j ∈ Set.range (linComb A : (σ → ℤ_[p]) → Matrix (Fin n) (Fin n) ℤ_[p])) ∧
      (∀ y, act f y ∈ W) ∧
      ∀ x ∈ W, ∃ y, ∀ i j, (p : ℤ_[p])^k ∣ act f y i j - (p : ℤ_[p])^(Nat.log p C) * x i j := by
  obtain ⟨c,lower,upper⟩ := image_bounds_of_padic_isogeny A _ k C iso
  let f := fun i j => linComb A (c i j)
  let e := padicLatticeEquiv p (Fin r × Fin n)
  let T := latticeBlockAction A (algebraMap ℤ_[p] ℚ_[p]) _ (padicLattice_preserved A) c
  have he (x : Fin r × Fin n → ℤ_[p]) :
      T (e x) = e (Function.uncurry (act f (Function.curry x))) := by
    apply Subtype.ext
    change integralBlockAction A (algebraMap ℤ_[p] ℚ_[p]) c ((algebraMap ℤ_[p] ℚ_[p]) ∘ x) = _
    rw [integralBlockAction_map]
    apply congrArg (fun u => (algebraMap ℤ_[p] ℚ_[p]) ∘ u)
    funext z
    rw [integralBlockAction_apply,Fintype.sum_prod_type]
    rfl
  refine ⟨f,fun i j => ⟨c i j,rfl⟩,?_,?_⟩
  · intro y
    have h := upper (Set.mem_range_self (f := T) (e (Function.uncurry y)))
    change Function.curry (e.symm (T _)) ∈ W at h
    rw [he,e.symm_apply_apply] at h
    exact h
  · intro x hx
    have hx' : e (Function.uncurry x) ∈ curriedLattice p W := by
      change Function.curry (e.symm (e _)) ∈ W
      rw [e.symm_apply_apply]
      exact hx
    obtain ⟨y,hy⟩ := lower _ hx'
    obtain ⟨w,rfl⟩ := e.surjective y
    change (T (e w)).val = _ at hy
    rw [he] at hy
    refine ⟨Function.curry w,fun i j => ?_⟩
    have h := congrFun hy (i,j)
    have eq : act f (Function.curry w) i j = (p : ℤ_[p])^(Nat.log p C) * x i j := by
      apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
      rw [map_mul,map_pow,map_natCast]
      exact h
    rw [eq,sub_self]
    exact dvd_zero _
end Q473Plus.Lie.Nearby
