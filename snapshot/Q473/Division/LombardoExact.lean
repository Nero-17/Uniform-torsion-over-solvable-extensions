import Q473.Division.Lombardo

/-! Lombardo's CM bound on one number field at a time, followed by the
finite maximum over the possible absolute degrees of that field. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety IntermediateField
namespace Q473.Division

/-- The geometric isogeny class contains a simple CM variety. The closure
and the isogeny are not required to be defined over the ground field. -/
def SimpleCMIsogenyClass {F : Type} [Field F] (Y : AbelianVariety F) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : IsAlgClosure F L)
    (B : AbelianVariety L) (i : B.sections (CMBasePoint L) →+
      Y.sections (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F L))))),
    SimpleCM B ∧ B.dim = Y.dim ∧
    RepresentedHom B Y (Spec.map (CommRingCat.ofHom (algebraMap F L))) i ∧
    Function.Surjective i ∧ Finite i.ker

theorem simpleCMIsogenyClass_of_fixed {K : Type} [Field K] [NumberField K]
    (H : Subgroup (Field.absoluteGaloisGroup K)) (Y : AbelianVariety (fixedField H))
    (h : SimpleCMModel H Y) : SimpleCMIsogenyClass Y := by
  letI : IsAlgClosure (fixedField H) (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top (fixedField H)⟩⟩
  exact ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance, h⟩

def LombardoAtDegree (degree dimension bound : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = degree →
    ∀ (Y : AbelianVariety F), Y.dim = dimension → SimpleCMIsogenyClass Y →
      ∀ (p : ℕ) [Fact p.Prime], RasmussenTamagawaCondition Y p → p ≤ bound

/-- Lombardo, Math. Res. Lett. 25 (2018), p. 1894, Theorem 1.4,
restricted to one degree and the geometrically simple CM case. -/
def LombardoGround : Prop :=
  ∀ degree dimension : ℕ, 0 < degree → 0 < dimension →
    ∃ bound : ℕ, LombardoAtDegree degree dimension bound

theorem lombardo_bounded_degree (h : LombardoGround) :
    ∃ bound : ℕ → ℕ → ℕ, ∀ (F : Type) [Field F] [NumberField F] (b : ℕ),
      Module.finrank ℚ F ≤ b → ∀ Y : AbelianVariety F, 0 < Y.dim → SimpleCMIsogenyClass Y →
        ∀ (p : ℕ) [Fact p.Prime], RasmussenTamagawaCondition Y p → p ≤ bound b Y.dim := by
  classical
  have hall (d g : ℕ) : ∃ c : ℕ, 0 < d → 0 < g → LombardoAtDegree d g c := by
    by_cases hd : 0 < d
    · by_cases hg : 0 < g
      · obtain ⟨c, hc⟩ := h d g hd hg
        exact ⟨c, fun _ _ => hc⟩
      · exact ⟨0, fun _ hpos => (hg hpos).elim⟩
    · exact ⟨0, fun hpos => (hd hpos).elim⟩
  choose C hC using hall
  refine ⟨fun b g => (Finset.range (b + 1)).sup (fun d => C d g), ?_⟩
  intro F _ _ b hb Y hg hCM p _ hp
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  exact (hC _ _ hd hg F rfl Y rfl hCM p hp).trans
    (Finset.le_sup (f := fun d => C d Y.dim) (Finset.mem_range.mpr (Nat.lt_succ_of_le hb)))

end Q473.Division
