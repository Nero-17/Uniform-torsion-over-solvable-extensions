import SearchGcdTest
import SearchCoeffPower
namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

def foldEqs (zero : R) : List (List (Formula R I)) →
    (List (Formula R I) → Test R I) → Test R I
  | [],k => k []
  | p :: t,k => foldEqs zero t fun q => gcdTest zero (p.length + q.length + 2) p q k

theorem foldEqs_spec (zero : R) (c : R → F) (hz : c zero = 0) (x : I → Ω)
    (ps : List (List (Formula R I))) :
    ∃ l, (∀ y, (coeffPoly c x l).eval y = 0 ↔
      ∀ p ∈ ps.map (coeffPoly c x), p.eval y = 0) ∧
      ∀ k, (foldEqs zero ps k).holds c x ↔ (k l).holds c x := by
  induction ps with
  | nil => exact ⟨[],fun y => by simp [coeffPoly],fun _ => Iff.rfl⟩
  | cons p t ih =>
    obtain ⟨q,hq,kq⟩ := ih
    obtain ⟨l,hl,kl⟩ := gcdTest_spec zero c hz x (p.length + q.length + 2) p q
    refine ⟨l,fun y => ?_,fun k => ?_⟩
    · rw [hl,rawGcd_spec _ _ _ (Nat.add_le_add (Nat.add_le_add (coeffPoly_natDegree c x p) (coeffPoly_natDegree c x q)) le_rfl) y,hq,
        List.map_cons,List.forall_mem_cons]
    · rw [foldEqs,kq,kl]
#print axioms foldEqs_spec
end Q473Plus.Effect.FiniteProof
