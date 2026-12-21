import Mathlib

open Module
namespace Q473Plus.Cad

/-- Restrictions to disjoint clopen pieces and extension by zero
give the product equivalence used by volume_marked_push_length. -/
noncomputable def volume_clopen_factors {K : Type*} [Field K]
    {C : Type*} [Fintype C] {F : Type*} [AddCommGroup F] [Module K F]
    {V : C → Type*} [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)]
    (res : ∀ c, F →ₗ[K] V c) (extend : ∀ c, V c →ₗ[K] F)
    (locality : ∀ x : F, (∀ c, res c x = 0) → x = 0)
    (same : ∀ c x, res c (extend c x) = x)
    (disjoint : ∀ c b, c ≠ b → ∀ x, res c (extend b x) = 0) :
    F ≃ₗ[K] (∀ c, V c) := by
  classical
  apply LinearEquiv.ofBijective (LinearMap.pi res)
  constructor
  · intro x y h
    apply sub_eq_zero.mp
    apply locality
    intro c
    rw [map_sub, sub_eq_zero]
    exact congrFun h c
  · intro y
    refine ⟨∑ b, extend b (y b), ?_⟩
    funext c
    change res c (∑ b, extend b (y b)) = y c
    rw [map_sum, Finset.sum_eq_single c]
    · exact same c _
    · intro b _ h
      exact disjoint c b (Ne.symm h) _
    · intro h
      exact (h (Finset.mem_univ _)).elim

theorem volume_clopen_additivity {K : Type*} [Field K]
    {C : Type*} [Fintype C] {F : Type*} [AddCommGroup F] [Module K F]
    {V : C → Type*} [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)]
    [∀ c, FiniteDimensional K (V c)]
    (res : ∀ c, F →ₗ[K] V c) (extend : ∀ c, V c →ₗ[K] F)
    (locality : ∀ x : F, (∀ c, res c x = 0) → x = 0)
    (same : ∀ c x, res c (extend c x) = x)
    (disjoint : ∀ c b, c ≠ b → ∀ x, res c (extend b x) = 0) :
    finrank K F = ∑ c, finrank K (V c) := by
  rw [(volume_clopen_factors res extend locality same disjoint).finrank_eq,
    Module.finrank_pi_fintype]

#print axioms volume_clopen_additivity
end Q473Plus.Cad
