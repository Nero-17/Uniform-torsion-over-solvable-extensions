import Q473Plus.Effect.NonemptyTest

namespace Q473Plus.Effect.Payload
open Atlas
open scoped Pointwise

variable {K : Type} [Field K] {n : ℕ}

def squareEquations (E : List (Formula K (Fin n))) :=
  E.flatMap fun x => E.map fun y => x.mul y

theorem equationIdeal_squareEquations (E : List (Formula K (Fin n))) :
    equationIdeal (squareEquations E) = (equationIdeal E)^2 := by
  rw [pow_two, equationIdeal, equationIdeal, Ideal.span_mul_span]
  congr 1
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x,hx,hmap⟩ := List.mem_flatMap.mp hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hmap
    exact ⟨x.poly id, ⟨x,hx,rfl⟩, y.poly id, ⟨y,hy,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, rfl⟩
    exact ⟨x.mul y, List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩, rfl⟩

theorem squareCheck_spec [DecidableEq K] (E : List (Formula K (Fin n))) (p : Formula K (Fin n)) :
    (∃ c, zeroCheck (squareEquations E) p c = true) ↔ p.poly id ∈ (equationIdeal E)^2 := by
  rw [← equationIdeal_squareEquations]
  exact zeroCheck_spec _ _

end Q473Plus.Effect.Payload

