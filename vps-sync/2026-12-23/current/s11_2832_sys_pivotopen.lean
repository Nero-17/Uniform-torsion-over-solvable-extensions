import s11_2832_aux_germmono
import Q473Plus.Effect.AffineRegular

namespace Q473.PivotOpen2832
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X] (M : X.Modules)

theorem pivot {I : Type} [Finite I] (line : isLineModule M)
    (s : I → Γ(M,⊤)) (j : I) (nz : s j ≠ 0) :
    ∃ (U : X.Opens) (h : genericPoint X ∈ U),
      letI : Nonempty U := ⟨⟨_,h⟩⟩
      IsAffineOpen U ∧
      (∀ (W : X.Opens), W ≤ U → ∀ y : Γ(M,W), ∃! a : Γ(X,W),
        a • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s j) = y) ∧
      ∃ r : I → Γ(X,U), r j = 1 ∧
        (∀ i, M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s i) =
          r i • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s j)) ∧
        ∀ i, genericValue M (s i) =
          (X.germToFunctionField U (r i) : X.functionField) • genericValue M (s j) := by
  obtain ⟨V,hV,⟨f⟩⟩ := line (genericPoint X)
  obtain ⟨b,hb⟩ := local_coefficient M V f (s j)
  have hn : (X.presheaf.germ V _ hV b : X.functionField) ≠ 0 := by
    intro he
    apply nz
    apply Q473.GermMono2832.genericValue_injective M line
    unfold genericValue
    rw [coefficient_at_generic M V f hV (s j) b hb, he, zero_smul, map_zero]
  have hp : genericPoint X ∈ X.basicOpen b :=
    (X.mem_basicOpen b _ hV).mpr (show IsUnit (X.presheaf.germ V _ hV b : X.functionField) from isUnit_iff_ne_zero.mpr hn)
  obtain ⟨U,aff,hU,sub⟩ := exists_isAffineOpen_mem_and_subset hp
  have frame (W : X.Opens) (hw : W ≤ U) (y : Γ(M,W)) :
      ∃! a : Γ(X,W), a • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s j) = y := by
    let g := hw.trans sub
    let l := g.trans (X.basicOpen_le b)
    obtain ⟨u, hu⟩ := restrict_unit b g
    let e := M.presheaf.map (homOfLE l).op (frameOfIso M V f)
    have eq : M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s j) =
        (u : Γ(X,W)) • e := by
      rw [hu]
      change _ = X.presheaf.map (homOfLE l).op b •
        M.presheaf.map (homOfLE l).op (frameOfIso M V f)
      rw [← Scheme.Modules.map_smul, ← hb, ← Functor.map_comp_apply]
      rfl
    obtain ⟨a,ha⟩ := iso_local_frame M V f W l y
    refine ⟨a * u.inv, ?_, ?_⟩
    · change (a * u.inv) • M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (s j) = y
      rw [eq, smul_smul, mul_assoc, u.inv_val, mul_one]
      exact ha
    · intro c hc
      rw [eq, smul_smul] at hc
      have hc' := frame_unique M V f l (c * ↑u) a (hc.trans ha.symm)
      rw [← hc', mul_assoc, u.val_inv, mul_one]
  refine ⟨U,hU,aff,frame,?_⟩
  choose r hr using fun i => (frame U le_rfl
    (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (s i))).exists
  refine ⟨r, (frame U le_rfl _).unique (hr j) (one_smul _ _), fun i => (hr i).symm, ?_⟩
  intro i
  have res (k : I) := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (le_top : U ≤ ⊤)) _ hU) (s k)
  simp only [ConcreteCategory.comp_apply] at res
  unfold genericValue
  rw [← res i, ← res j, ← hr i]
  exact (underlyingModule M).germ_smul _ U hU (r i) _
end Q473.PivotOpen2832
