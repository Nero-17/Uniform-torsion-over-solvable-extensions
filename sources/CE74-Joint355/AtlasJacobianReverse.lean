import AtlasJacobianParam

namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload MvPolynomial
variable {L : Type} [Field L] {b : ℕ}

theorem jacobianReverse (E : List (Formula L (Fin b))) (G : Fin b → Formula L (Fin b))
    (hq : ∀ q ∈ E, (q.substitute G).poly id ∈ equationIdeal (squareEquations E))
    (hx : ∀ i, (Formula.sub (G i) (.var i)).poly id ∈ equationIdeal E) :
    ∃ (B : Fin E.length → Fin E.length → Fin E.length → MvPolynomial (Fin b) L)
      (C : Fin b → Fin E.length → MvPolynomial (Fin b) L),
      (∀ j, ((E.get j).substitute G).poly id =
        ∑ u, ∑ v, B j u v * ((E.get u).poly id * (E.get v).poly id)) ∧
      ∀ i, (Formula.sub (G i) (.var i)).poly id = ∑ u, C i u * (E.get u).poly id := by
  have linear : equationIdeal E =
      Ideal.span (Set.range fun u : Fin E.length => (E.get u).poly id) := by
    unfold equationIdeal
    apply congrArg Ideal.span
    ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨u, rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, List.get_mem E u, rfl⟩
  have square : equationIdeal (squareEquations E) =
      Ideal.span (Set.range fun uv : Fin E.length × Fin E.length =>
        (E.get uv.1).poly id * (E.get uv.2).poly id) := by
    unfold equationIdeal
    apply congrArg Ideal.span
    ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨x, hx', hm⟩ := List.mem_flatMap.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      obtain ⟨u, rfl⟩ := List.mem_iff_get.mp hx'
      obtain ⟨v, rfl⟩ := List.mem_iff_get.mp hy
      exact ⟨(u,v), rfl⟩
    · rintro ⟨⟨u,v⟩, rfl⟩
      exact ⟨(E.get u).mul (E.get v), List.mem_flatMap.mpr
        ⟨_, List.get_mem E u, List.mem_map.mpr ⟨_, List.get_mem E v, rfl⟩⟩, rfl⟩
  rw [square] at hq
  rw [linear] at hx
  choose B hB using fun j => Ideal.mem_span_range_iff_exists_fun.mp (hq _ (List.get_mem E j))
  choose C hC using fun i => Ideal.mem_span_range_iff_exists_fun.mp (hx i)
  refine ⟨fun j u v => B j (u,v), C, ?_, fun i => (hC i).symm⟩
  intro j
  simpa only [Fintype.sum_prod_type] using (hB j).symm

#print axioms jacobianReverse
end Q473Plus.Effect.Atlas.Query
