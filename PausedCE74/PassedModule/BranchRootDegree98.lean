import SearchLift19Wide
namespace Q473Plus.Effect.FiniteProof.Lift19
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem branchRootDegree98 {d : ℕ} (P : Polynomial K)
    (monic : P.Monic) (deg : P.natDegree ≤ d) :
    ¬ ∃ f : Fin (d+1) → (Fin 1 → Ω), Function.Injective f ∧
      ∀ i, Polynomial.aeval (f i 0) P = 0 := by
  classical
  rintro ⟨f,hf,root⟩
  let Q := P.map (algebraMap K Ω)
  have nz : Q ≠ 0 := (monic.map (algebraMap K Ω)).ne_zero
  have mem : ∀ i, f i 0 ∈ Q.roots.toFinset := by
    intro i
    rw [Multiset.mem_toFinset,Polynomial.mem_roots nz]
    change Polynomial.eval (f i 0) (P.map (algebraMap K Ω)) = 0
    rw [Polynomial.eval_map]
    exact root i
  let g : Fin (d+1) → ↥(Q.roots.toFinset) := fun i => ⟨f i 0,mem i⟩
  have inj : Function.Injective g := by
    intro i j eq
    apply hf
    funext k
    rw [Subsingleton.elim k (0 : Fin 1)]
    exact congrArg Subtype.val eq
  have le : d+1 ≤ Q.roots.toFinset.card := by
    simpa using Fintype.card_le_of_injective g inj
  apply Nat.not_succ_le_self d
  exact le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' Q).trans (Polynomial.natDegree_map_le.trans deg)))

#print axioms branchRootDegree98
end Q473Plus.Effect.FiniteProof.Lift19
