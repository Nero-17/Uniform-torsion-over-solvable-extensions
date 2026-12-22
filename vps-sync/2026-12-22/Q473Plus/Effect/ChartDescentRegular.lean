import Q473Plus.Effect.DirectThreshold
namespace Q473Plus.Effect
open Filter
variable {k S J : Type} [Field k] [Field S] [Algebra k S]

theorem clear_principal (B : Subalgebra k S) (u : S) (hu : u ∈ B) (hn : u ≠ 0) :
    ∀ x ∈ Algebra.adjoin k (insert u⁻¹ (B : Set S)), ∀ᶠ b : ℕ in atTop, x * u^b ∈ B := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with e|e
        · subst x
          filter_upwards [eventually_ge_atTop 1] with b hb
          obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
          rw [pow_add,pow_one,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
          exact B.pow_mem hu _
        exact Eventually.of_forall fun b => B.mul_mem e (B.pow_mem hu _)
      | algebraMap c =>
        exact Eventually.of_forall fun _ => B.mul_mem (B.algebraMap_mem c) (B.pow_mem hu _)
      | add x y _ _ hx hy =>
        filter_upwards [hx,hy] with b h₁ h₂
        rw [add_mul]
        exact B.add_mem h₁ h₂
      | mul x y _ _ hx hy =>
        obtain ⟨m,hm⟩ := eventually_atTop.mp hx
        obtain ⟨n,hn'⟩ := eventually_atTop.mp hy
        filter_upwards [eventually_ge_atTop (m+n)] with b hb
        obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
        rw [Nat.add_assoc,pow_add,mul_mul_mul_comm]
        exact B.mul_mem (hm m le_rfl) (hn' _ (Nat.le_add_right _ _))

theorem regular_descent (B : Subalgebra k S) (f : J → B)
    (nz : ∀ j, (f j : S) ≠ 0) (cover : Ideal.span (Set.range f) = ⊤)
    (x : S) (reg : ∀ j, x ∈ Algebra.adjoin k (insert (f j : S)⁻¹ (B : Set S))) :
    x ∈ B := by
  let M := LinearMap.range (Algebra.linearMap B S)
  suffices x ∈ M by
    obtain ⟨a,rfl⟩ := this
    exact a.property
  apply M.mem_of_span_eq_top_of_smul_pow_mem _ cover
  rintro ⟨_,j,rfl⟩
  obtain ⟨n,hn⟩ := (clear_principal B _ (f j).property (nz j) x (reg j)).exists
  refine ⟨n,⟨⟨_,hn⟩,?_⟩⟩
  rw [Algebra.smul_def,map_pow]
  exact mul_comm x ((f j : S)^n)
end Q473Plus.Effect
