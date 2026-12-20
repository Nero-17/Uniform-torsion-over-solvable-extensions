import AtlasStrat23Square
import AtlasStrat23Prefix

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload CategoryTheory AlgebraicGeometry MvPolynomial
open Extend19 Atlas Atlas.Query Leaf19 Degree SearchProgramRoot Payload.GeometricFamily Project19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K B T : Type} [Field K]

theorem chartIdeal_order (E H : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) :
    chartIdeal (H ++ E) g = chartIdeal (E ++ H) g := by
  apply le_antisymm <;> apply Ideal.span_mono <;> apply Set.insert_subset_insert <;>
    apply Set.image_mono <;> intro p hp <;> exact List.mem_append.mpr (List.mem_append.mp hp).symm

theorem chartFamily_order (E H : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) :
    chartFamily (H ++ E) g = chartFamily (E ++ H) g := by
  let build (I : Ideal (MvPolynomial (Option (B ⊕ T)) K)) : GeometricFamily K :=
    let j : MvPolynomial B K →ₐ[K] (MvPolynomial (Option (B ⊕ T)) K ⧸ I) :=
      (Ideal.Quotient.mkₐ K I).comp (rename (fun b => some (Sum.inl b)))
    let π := Spec.map (CommRingCat.ofHom j.toRingHom)
    ⟨Spec (CommRingCat.of (MvPolynomial (Option (B ⊕ T)) K ⧸ I)),
      Spec (CommRingCat.of (MvPolynomial B K)), π,
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial B K))),
      closure (Set.range π), Set.univ⟩
  exact congrArg build (chartIdeal_order E H g)

theorem wideCells_closed_order {I : Type} (J : I → Type) (D : ℕ)
    {x : WidthKey I D} (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (a v : wideTables J x) (hv : v ∈ wideCells J D (x := x) qs a)
    (closed : v.2.2 = a.2.2) (enc : ℕ → K) :
    ∃ H : List (EquationCode (baseIndex x ⊕ pointIndex J x)),
      v.1 = a.1 ∧
      chartFamily (v.2.1.map (decodeEquation enc)) (v.2.2.map (decodeEquation enc)).prod =
        chartFamily ((a.2.1 ++ H).map (decodeEquation enc)) (a.2.2.map (decodeEquation enc)).prod ∧
      let g := (a.2.2.map (decodeEquation enc)).prod
      let E := a.2.1.map (decodeEquation enc)
      let L := (a.2.1 ++ H).map (decodeEquation enc)
      ∃ j : (chartFamily L g).X ⟶ (chartFamily E g).X,
        j ≫ (chartFamily E g).π = (chartFamily L g).π ∧
        (chartFamily L g).base ⊆ (chartFamily E g).base := by
  obtain ⟨H,G,rfl⟩ := wideCells_prefix_rows J D qs a v hv
  refine ⟨H,rfl,?_,?_⟩
  · change G ++ a.2.2 = a.2.2 at closed
    change chartFamily ((H ++ a.2.1).map (decodeEquation enc))
      ((G ++ a.2.2).map (decodeEquation enc)).prod = _
    rw [closed,List.map_append,List.map_append]
    exact chartFamily_order (a.2.1.map (decodeEquation enc)) (H.map (decodeEquation enc))
      (a.2.2.map (decodeEquation enc)).prod
  · rw [List.map_append]
    exact chart_closed_cut (a.2.1.map (decodeEquation enc)) (H.map (decodeEquation enc))
      (a.2.2.map (decodeEquation enc)).prod

#print axioms wideCells_closed_order
end Q473Plus.Effect.FiniteProof.Strat23Support
