import SearchPostEnd
import Q473Plus.Effect.CutCoefficient
namespace Q473Plus.Effect.FiniteProof
open Machine Degree
variable {α I : Type} [DecidableEq α]
    (root : I → ℕ → α) (parse : I → ℕ → ℕ → Option (α × List (Strata α)))
    (D : ℕ)
    (halt : ∀ i e, 1 ≤ e → e ≤ D → CanPost (parse i e) (root i e))

def searchProgramOutput (i : I) (e : ℕ) : List ℕ × ℕ :=
  if h : 1 ≤ e ∧ e ≤ D then
    let ticket := postTicket (parse i e) (root i e) (halt i e h.1 h.2)
    (ticket.val, value (root i e) (post (parse i e) ticket.val []))
  else ([],0)

theorem searchProgramOutput_spec (i : I) (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ D) :
    let out := searchProgramOutput root parse D halt i e
    (root i e,out.2) ∈ post (parse i e) out.1 [] ∧
      out.2 = postBound (parse i e) (root i e) (halt i e lo hi) := by
  unfold searchProgramOutput
  rw [dif_pos (And.intro lo hi)]
  exact ⟨value_mem _ _ (postTicket (parse i e) (root i e) (halt i e lo hi)).property,rfl⟩

def searchProgramBound [Fintype I] : ℕ :=
  ∑ i, degreeMaximum D (fun e => (searchProgramOutput root parse D halt i e).2)

theorem searchProgramCount [Fintype I] {K : Type} [Field K] [CharZero K]
    {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K))
    (sound : ∀ i e (lo : 1 ≤ e) (hi : e ≤ D),
      Degree.familyBound (cutRanked (eqs i) e).family
        (postBound (parse i e) (root i e) (halt i e lo hi)))
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ D) {Y : Type}
    (chart : (Σ i, points (eqs i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ searchProgramBound root parse D halt := by
  refine cut_degree_charts eqs D (fun i e => (searchProgramOutput root parse D halt i e).2)
    ?_ hd chart cover
  intro i e lo hi
  rw [(searchProgramOutput_spec root parse D halt i e lo hi).2]
  exact sound i e lo hi

#print axioms searchProgramCount
end Q473Plus.Effect.FiniteProof
