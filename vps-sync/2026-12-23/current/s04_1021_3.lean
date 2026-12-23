import SearchBasic
namespace Q473Plus.Effect.FiniteProof
open Atlas Polynomial
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]

theorem elimination1021_same_branch (zero one : R) (c : R → F)
    (hz : c zero = 0) (ho : c one = 1) (b : Basic R (Option I)) (x : I → Ω) :
    ∃ g : Polynomial Ω,
      (∀ y, g.eval y = 0 ↔ ∀ p ∈ (b.equations.map (expand zero one)).map
        (coeffPoly c x), p.eval y = 0) ∧
      ((eliminateBasic zero one b).holds c x ↔
        (g = 0 ∧ coeffPoly c x (expand zero one b.invert) ≠ 0) ∨
        (g ≠ 0 ∧ 0 < g.natDegree ∧
          ¬ g ∣ (coeffPoly c x (expand zero one b.invert)) ^ g.natDegree)) ∧
      ((eliminateBasic zero one b).holds c x ↔
        ∃ y : Ω, b.holds c (fun i => Option.elim i y x)) := by
  obtain ⟨l,roots,k⟩ := foldEqs_spec zero c hz x (b.equations.map (expand zero one))
  refine ⟨coeffPoly c x l, roots, ?_, eliminateBasic_spec zero one c hz ho b x⟩
  rw [eliminateBasic,k,qualifiedTest_spec zero one c hz ho x]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨hn,nd⟩
    refine ⟨hn, Nat.pos_of_ne_zero ?_, nd⟩
    intro h
    obtain ⟨a,ha,_⟩ := (qualified_root_iff _ _ hn).mpr nd
    apply hn
    rw [eq_C_of_natDegree_eq_zero h] at ha ⊢
    rw [eval_C] at ha
    rw [ha,map_zero]
  · exact fun h => ⟨h.1,h.2.2⟩

#print axioms elimination1021_same_branch
end Q473Plus.Effect.FiniteProof
