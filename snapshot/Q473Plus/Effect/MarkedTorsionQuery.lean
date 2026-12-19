import Q473Plus.Effect.MultipleQuery
import Q473Plus.Effect.LiftUnit
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r m : ℕ}

def markedTorsion (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (N : ℕ) (origin : Fin r → I) (mark : Fin m → Fin r → I) : Query R I :=
  .both (.both (onPoint one P origin) (onSum G origin origin origin))
    (eachQuery one fun i => .both (onPoint one P (mark i))
      (rename (Sum.elim (mark i) origin) (multipleQuery one P G N)))

theorem markedTorsion_spec (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (N : ℕ) (origin : Fin r → I) (mark : Fin m → Fin r → I)
    (c : R → k) (S : Set (Fin r → Ω)) [AddCommGroup S]
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (graph : ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ a + b = d)
    (x : I → Ω) :
    holds c (markedTorsion one P G N origin mark) x ↔
      x ∘ origin = (0 : S).val ∧ ∃ b : Fin m → S, ∀ i, x ∘ mark i = (b i).val ∧ N • b i = 0 := by
  have eq (i) : x ∘ Sum.elim (mark i) origin = Sum.elim (x ∘ mark i) (x ∘ origin) := by
    funext t;cases t <;> rfl
  simp only [markedTorsion,holds,onPoint_spec,onSum_spec,eachQuery_spec,holds_rename,eq]
  constructor
  · rintro ⟨⟨ho,hg⟩,h⟩
    let o : S := ⟨x ∘ origin,(points _).mpr ho⟩
    have zero : o = 0 := by simpa using (graph o o o).mp hg
    let b : Fin m → S := fun i => ⟨x ∘ mark i,(points _).mpr (h i).1⟩
    exact ⟨congrArg Subtype.val zero,b,fun i => ⟨rfl,
      ((multipleQuery_spec one P G c S points graph N (b i) o).mp (h i).2).trans zero⟩⟩
  · rintro ⟨ho,b,hb⟩
    rw [ho]
    refine ⟨⟨(points _).mp (0 : S).property,(graph 0 0 0).mpr (zero_add _)⟩,?_⟩
    intro i
    rw [(hb i).1]
    exact ⟨(points _).mp (b i).property,(multipleQuery_spec one P G c S points graph N _ _).mpr (hb i).2⟩
end Q473Plus.Effect.Atlas.Query
