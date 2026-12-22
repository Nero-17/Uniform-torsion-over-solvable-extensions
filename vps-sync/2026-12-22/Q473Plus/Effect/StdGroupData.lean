import Q473Plus.Effect.StdGroupTest
import Q473Plus.Effect.StdGroupCone
import Q473Plus.Effect.StdGroupRelation
import Q473Plus.Effect.StdGroupSegre
import Q473Plus.Effect.StdGroupComponents
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {p t l n r : ℕ}

def groupData (idx : Fin n ≃ TripleIndex r) (D : ℕ)
    (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (Q : Ideal (MvPolynomial (Fin 1 × Fin n) Ω)) : Prop :=
  (∀ a b d : Fin r → Ω, normalized a → normalized b → normalized d →
    groupRel idx Q a b d → a ∈ groupCone P ∧ b ∈ groupCone P ∧ d ∈ groupCone P) ∧
  ∃ _A : AddCommGroup (groupCone P),
    (∀ a b d : groupCone P, groupRel idx Q a.val b.val d.val ↔ a + b = d) ∧
    ∀ i : Fin D, Function.Surjective fun a : groupCone P => (i.val+1) • a

def groupPointQuery (one : R) (g : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r)) :
    Query R (Fin r ⊕ Fin p) :=
  rename (Sum.elim Sum.inr (fun j => Sum.inl j.2)) (coneQuery one g)

def groupDataQuery (one : R) (g : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (h : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n)) (idx : Fin n ≃ TripleIndex r)
    (D : ℕ) : Query R (Fin p) :=
  stdGroupTest one (groupPointQuery one g) (groupSegre one h idx) D

set_option maxHeartbeats 2000000 in
theorem groupDataQuery_spec (c : R → k) (one : R)
    (g : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (h : Fin t → Formula (R ⊕ Fin p) (Fin 1 × Fin n)) (idx : Fin n ≃ TripleIndex r)
    (D : ℕ) (x : Fin p → Ω) :
    holds c (groupDataQuery one g h idx D) x ↔
      groupData idx D (coneIdeal c g x) (coneIdeal c h x) := by
  have e : normCarrier c (groupPointQuery one g) x = groupCone (coneIdeal c g x) := by
    ext a
    change holds c (groupPointQuery one g) (Sum.elim a x) ∧ normalized a ↔
      (fun j : Fin 1 × Fin r => a j.2) ∈ zeroLocus Ω (coneIdeal c g x) ∧ normalized a
    rw [groupPointQuery,holds_rename,← coneQuery_spec c one]
    have eq : Sum.elim a x ∘ Sum.elim Sum.inr (fun j : Fin 1 × Fin r => Sum.inl j.2) =
        Sum.elim x (fun j : Fin 1 × Fin r => a j.2) := by
      funext j; cases j <;> rfl
    rw [eq]
  rw [groupDataQuery,stdGroupTest_spec,e]
  simp only [groupData,groupRel,groupSegre_spec]

theorem groupData_components {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite B]
    (D : ℕ) (p : A →+ B) (onto : Function.Surjective p) (bound : Nat.card B ≤ D)
    (divisible : Subsingleton B → ∀ n : ℕ, 0 < n →
      Function.Surjective (fun a : A => n • a)) :
    (∀ i : Fin D, Function.Surjective fun a : A => (i.val+1) • a) ↔ Subsingleton B :=
  ⟨fun h => std_group_components p onto bound (factorial_surj_of_each D h),
    fun h i => divisible h _ (Nat.succ_pos _)⟩
end Q473Plus.Effect.Atlas.Query

