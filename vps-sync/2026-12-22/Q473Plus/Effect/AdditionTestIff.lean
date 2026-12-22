import Q473Plus.Effect.OutputInside
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

theorem additionTest_iff (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (c : R → k) (solver : Query R Empty → Bool)
    (correct : ∀ q, solver q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (S : Set (Fin r → Ω)) (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v) :
    solver (additionTest one P G) = true ↔
      ∃ A : AddCommGroup S, ∀ a b : S, ∀ u : Fin r → Ω, normalized u →
        (holds c G (triple a.val b.val u) ↔ (a + b).val = u) := by
  constructor
  · intro ok
    obtain ⟨A,h⟩ := additionTest_group one P G c solver correct S points ok
    rw [correct,additionTest,holds,holds] at ok
    have inside := (outputInside_spec one P G c S points).mp ok.2.1
    refine ⟨A,?_⟩
    intro a b u hu
    constructor
    · intro hg
      let d : S := ⟨u,(points u).mpr ⟨hu,inside a b u hu hg⟩⟩
      exact congrArg Subtype.val ((h a b d).mp hg)
    · rintro rfl
      exact (h a b _).mpr rfl
  · rintro ⟨A,h⟩
    have graph (a b d : S) : holds c G (triple a.val b.val d.val) ↔ a + b = d :=
      (h a b d.val ((points _).mp d.property).1).trans Subtype.val_inj
    rw [correct,additionTest,holds,holds,bijectiveSentence_spec,outputInside_spec one P G c S points,
      groupSentence_group one P G c S points (· + ·) graph]
    refine ⟨?_,?_,A,fun _ _ => rfl⟩
    · intro x hx
      obtain ⟨ha,hb⟩ := (pairTarget_spec c one P x).mp hx
      let a : S := ⟨_,(points _).mpr ha⟩
      let b : S := ⟨_,(points _).mpr hb⟩
      have hn := ((points _).mp (a+b).property).1
      refine ⟨(a+b).val,(graphOutput_spec c one G _ _).mpr ⟨hn,(h a b _ hn).mpr rfl⟩,?_⟩
      intro u hu
      obtain ⟨nu,gu⟩ := (graphOutput_spec c one G _ _).mp hu
      exact ((h a b u nu).mp gu).symm
    · intro a b u hu hg
      rw [← (h a b u hu).mp hg]
      exact ((points _).mp (a+b).property).2
end Q473Plus.Effect.Atlas.Query
