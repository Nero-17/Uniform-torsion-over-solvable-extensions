import CommonPrepareSteps
import CommonSmoothOpen
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K α : Type} [Field K] (a : Ranked K) (V : a.family.B.Opens)
  (occ : α → ℕ → Prop) (root left right : α)
  (parent : ∀ k, occ root k → a.family.occurs k)
  (op : ∀ k, (a.family.rebase V.ι).occurs k → occ left k)
  (cl : ∀ k, (a.family.closedRebase ⟨(V : Set a.family.B)ᶜ,V.isOpen.isClosed_compl⟩).occurs k →
    occ right k)
include parent op cl in
theorem smoothSplitSafe (k : ℕ) (hk : occ root k) :
    sampleCheck occ k (.restrict [left,right]) := by
  obtain ⟨x,hx,⟨e⟩⟩ := parent k hk
  by_cases h : x (IsLocalRing.closedPoint K) ∈ V
  · obtain ⟨y,hy⟩ := lift_open_field_point V x h
    exact ⟨left,by simp,op k (a.family.rebaseOccurs V.ι hx y hy e)⟩
  · exact ⟨right,by simp,cl k (a.family.closedRebaseOccurs _ hx h e)⟩

theorem smoothSplitPrepare [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool) (good : α → Prop) (rank : α → ℕ × ℕ)
    [IsIntegral a.family.B] (ne : (V : Set a.family.B).Nonempty)
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d)
    (hr : rank root = a.rank)
    (hc : rank right = (a.closedOpenChild V D lt dim ne).val.rank)
    (gr : good right) (t : ℕ) (yes : verify root (.restrict [left,right]) t = true)
    (openPrep : Preparation verify good rank (rank root) left) :
    Preparation verify good rank (rank root) root := by
  apply Preparation.restrict yes
  intro y hy
  simp at hy
  rcases hy with rfl | rfl
  · exact openPrep
  · apply Preparation.lower _ gr
    rw [hr,hc]
    exact (a.closedOpenChild V D lt dim ne).property
#print axioms smoothSplitSafe
#print axioms smoothSplitPrepare
end Q473Plus.Effect.FiniteProof
