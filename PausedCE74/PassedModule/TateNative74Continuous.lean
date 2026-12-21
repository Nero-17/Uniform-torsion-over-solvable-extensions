import TateNative67Small
namespace Q473Plus.Cad.Fiber7
variable {U B : Type} [Group U] [TopologicalSpace U] [Group B] [TopologicalSpace B]
    [T2Space B] [Finite B]

theorem continuousFinite74 (t : Finset U)
    (ht : Dense (Subgroup.closure (↑t : Set U) : Set U)) :
    {f : U →* B | Continuous f}.Finite := by
  classical
  let ev : {f : U →* B // Continuous f} → (↥t → B) := fun f x => f.val x.val
  have inj : Function.Injective ev := by
    intro f g he
    let E : Subgroup U :=
      { carrier := {x | f.val x = g.val x}
        one_mem' := (map_one f.val).trans (map_one g.val).symm
        mul_mem' := by
          intro x y hx hy
          exact (map_mul f.val x y).trans ((congrArg₂ (· * ·) hx hy).trans (map_mul g.val x y).symm)
        inv_mem' := by
          intro x hx
          exact (map_inv f.val x).trans ((congrArg Inv.inv hx).trans (map_inv g.val x).symm) }
    have inc : Subgroup.closure (↑t : Set U) ≤ E := by
      apply sInf_le
      change (↑t : Set U) ⊆ (E : Set U)
      intro x hx
      exact congrFun he ⟨x,hx⟩
    have closed : IsClosed (E : Set U) := isClosed_eq f.property g.property
    have sub : closure (Subgroup.closure (↑t : Set U) : Set U) ⊆ (E : Set U) :=
      closure_minimal inc closed
    apply Subtype.ext
    exact MonoidHom.ext (fun x => sub (ht x))
  exact Set.finite_coe_iff.mp (Finite.of_injective ev inj)

theorem continuousStabilizers74 (t : Finset U)
    (ht : Dense (Subgroup.closure (↑t : Set U) : Set U))
    {X : Type} [Finite X] [MulAction B X] :
    {H : Subgroup U | ∃ ρ : U →* B, Continuous ρ ∧
      ∃ x : X, (MulAction.stabilizer B x).comap ρ = H}.Finite := by
  have h := continuousFinite74 (B := B) t ht
  apply ((h.prod (Set.finite_univ (α := X))).image
    (fun p => (MulAction.stabilizer B p.2).comap p.1)).subset
  rintro H ⟨ρ, hρ, i, rfl⟩
  exact ⟨(ρ, i), ⟨hρ, Set.mem_univ i⟩, rfl⟩

end Q473Plus.Cad.Fiber7
