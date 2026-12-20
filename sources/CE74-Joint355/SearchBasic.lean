import SearchModTest
import SearchFoldEqs
import SearchFold
import SearchClosed
namespace Q473Plus.Effect.FiniteProof
open Atlas Payload
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
def qualifiedTest (zero one : R) (l g : List (Formula R I)) : Test R I :=
  splitCoeffs g
    (splitCoeffs l (.zero (.coeff one)) (fun _ _ => .zero (.coeff zero)))
    fun u a =>
      let p := powCoeffs zero one l u.length
      modTest zero one u a (p.length + 1) p

theorem qualifiedTest_spec (zero one : R) (c : R → F) (hz : c zero = 0) (ho : c one = 1)
    (x : I → Ω) (l g : List (Formula R I)) :
    (qualifiedTest zero one l g).holds c x ↔
      (coeffPoly c x g = 0 ∧ coeffPoly c x l ≠ 0) ∨
      (coeffPoly c x g ≠ 0 ∧ ¬ coeffPoly c x g ∣ (coeffPoly c x l) ^ (coeffPoly c x g).natDegree) := by
  apply splitCoeffs_spec c x g _ _ (fun p =>
    (p = 0 ∧ coeffPoly c x l ≠ 0) ∨ (p ≠ 0 ∧ ¬ p ∣ (coeffPoly c x l) ^ p.natDegree))
  · simp only [ne_eq,not_true_eq_false,and_false,false_and,true_and,or_false]
    apply splitCoeffs_spec c x l _ _ (fun p => p ≠ 0)
    · simp [Test.holds,Formula.poly,ho]
    · intro u a ha
      simp [Test.holds,Formula.poly,hz,(coeffPoly_degree c x u a ha).1]
  · intro u a ha
    obtain ⟨hn,hd,_⟩ := coeffPoly_degree c x u a ha
    let p := powCoeffs zero one l u.length
    rw [modTest_spec zero one c hz ho x u a ha]
    have h := not_congr (pseudoRemainder_test _ hn (coeffPoly_natDegree c x p))
    refine h.trans ?_
    rw [hd]
    simp only [p,coeffPoly_pow zero one c hz ho,hn,ne_eq,not_false_eq_true,
      false_and,true_and,false_or]

def eliminateBasic (zero one : R) (b : Basic R (Option I)) : Test R I :=
  foldEqs zero (b.equations.map (expand zero one))
    (qualifiedTest zero one (expand zero one b.invert))

theorem eliminateBasic_spec [IsAlgClosed Ω] (zero one : R) (c : R → F)
    (hz : c zero = 0) (ho : c one = 1) (b : Basic R (Option I)) (x : I → Ω) :
    (eliminateBasic zero one b).holds c x ↔ ∃ y : Ω, b.holds c (fun i => Option.elim i y x) := by
  obtain ⟨l,roots,k⟩ := foldEqs_spec zero c hz x (b.equations.map (expand zero one))
  rw [eliminateBasic,k,qualifiedTest_spec zero one c hz ho x,
    basic_fold_iff zero one c hz ho b x _ roots]

def decideAtlas := decideClosed (eliminateBasic [] [(1,1)])

theorem decideAtlas_correct : QEAnswers decideAtlas := by
  apply closed_correct
  intro L Ω _ _ _ _ _ α J b x
  exact eliminateBasic_spec [] [(1,1)] (Payload.value α) rfl (by simp [Payload.value]) b x
#print axioms decideAtlas_correct
end Q473Plus.Effect.FiniteProof
