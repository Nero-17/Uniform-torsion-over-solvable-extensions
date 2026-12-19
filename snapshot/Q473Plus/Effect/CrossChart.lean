import Q473Plus.Effect.ProjectedRatio
import Q473Plus.Effect.ChartChain
import Q473Plus.Effect.GenericMinorBasis
namespace Q473Plus.Effect.Payload
open Module Atlas KaehlerDifferential
variable (K F : Type) [Field K] [Field F] [Algebra K F] (m : ℕ)
structure CrossChart where
  n : ℕ
  x : Fin n → F
  P : Matrix (Fin n) (Fin n) F
  σ : Fin m → Fin n
  nz : (Matrix.of fun i j => P (σ i) (σ j)).det ≠ 0
  coord : ∃ t : KaehlerDifferential K F →ₗ[F] (Fin n → F),
    ∀ i j, t (D K F (x j)) i = P i j

variable {K F m}
namespace CrossChart
variable (A B C : CrossChart K F m)

def samples (i : Fin m) := A.x (A.σ i)

theorem basis_exists [FiniteDimensional F (KaehlerDifferential K F)]
    (dim : finrank F (KaehlerDifferential K F) = m) :
    ∃ b : Basis (Fin m) F (KaehlerDifferential K F), ∀ i, b i = D K F (A.samples i) := by
  obtain ⟨t,ht⟩ := A.coord
  let s := LinearMap.pi fun i => (LinearMap.proj (A.σ i)).comp t
  refine generic_minor_basis dim _ s ?_
  simpa only [s,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply,samples,ht] using A.nz

noncomputable def basis [FiniteDimensional F (KaehlerDifferential K F)]
    (dim : finrank F (KaehlerDifferential K F) = m) := (A.basis_exists dim).choose

def change (p q : Fin m → Formula K (Fin A.n)) :=
  projectedRatio A.P A.σ (fun j k => chartQuotPartial A.x k (p j) (q j))

theorem change_correct [FiniteDimensional F (KaehlerDifferential K F)]
    (dim : finrank F (KaehlerDifferential K F) = m)
    (p q : Fin m → Formula K (Fin A.n))
    (rep : ∀ i, B.samples i = chartExpression A.x (p i) / chartExpression A.x (q i)) :
    A.change p q = (A.basis dim).det (B.basis dim) := by
  obtain ⟨t,ht⟩ := A.coord
  refine projectedRatio_correct A.P A.σ _ _ t ht (A.basis dim)
    (A.basis_exists dim).choose_spec A.nz (B.basis dim) ?_
  intro j
  rw [basis,(B.basis_exists dim).choose_spec,rep,chart_chain_div]

end CrossChart
end Q473Plus.Effect.Payload
