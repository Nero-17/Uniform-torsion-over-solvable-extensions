import Mathlib

namespace Q473.SumTen

variable {R E : Type*} [CommRing R] [Nontrivial R] [Field E] [Algebra R E]
abbrev W (E : Type*) := (E × E) → E × E
variable (A B : Submodule R (W E))

theorem separate (ω : E) (hne : 2 * ω ≠ 0)
    (ha : ∀ T ∈ A, ∀ x : E × E, T (ω • x) = ω • T x)
    (hb : ∀ T ∈ B, ∀ x : E × E, T (ω • x) = (-ω) • T x) :
    Disjoint A B := by
  apply Submodule.disjoint_def.mpr
  intro T hA hB
  funext x
  have e := (ha T hA x).symm.trans (hb T hB x)
  have z : (2 * ω) • T x = 0 := by
    rw [two_mul, add_smul]
    rw [neg_smul] at e
    exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp z).resolve_left hne

def addMap : (A × B) →ₗ[R] ↥(A ⊔ B) where
  toFun p := ⟨p.1.val + p.2.val, Submodule.mem_sup.mpr
    ⟨_, p.1.property, _, p.2.property, rfl⟩⟩
  map_add' p q := by
    apply Subtype.ext
    change (p.1.val + q.1.val) + (p.2.val + q.2.val) =
      (p.1.val + p.2.val) + (q.1.val + q.2.val)
    abel
  map_smul' r p := by
    apply Subtype.ext
    exact (smul_add r p.1.val p.2.val).symm

theorem bijective (d : Disjoint A B) : Function.Bijective (addMap A B) := by
  constructor
  · intro p q h
    have e : p.1.val + p.2.val = q.1.val + q.2.val := congrArg Subtype.val h
    have eq : p.1.val - q.1.val = q.2.val - p.2.val := by
      calc
        _ = (p.1.val + p.2.val) - q.1.val - p.2.val := by abel
        _ = _ := by rw [e]; abel
    have z : p.1.val - q.1.val = 0 :=
      Submodule.disjoint_def.mp d (p.1.val - q.1.val) (A.sub_mem p.1.property q.1.property)
        (eq.symm ▸ B.sub_mem q.2.property p.2.property)
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp z))
      (Subtype.ext (sub_eq_zero.mp (eq.symm.trans z)).symm)
  · intro y
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp y.property
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext e⟩

noncomputable def glue (d : Disjoint A B) : (A × B) ≃ₗ[R] ↥(A ⊔ B) :=
  LinearEquiv.ofBijective (addMap A B) (bijective A B d)

theorem sumTen (ω : E) (hne : 2 * ω ≠ 0)
    (ha : ∀ T ∈ A, ∀ x : E × E, T (ω • x) = ω • T x)
    (hb : ∀ T ∈ B, ∀ x : E × E, T (ω • x) = (-ω) • T x)
    (a : Module.Basis (Fin 6) R A) (b : Module.Basis (Fin 4) R B) :
    ∃ c : Module.Basis (Fin 10) R ↥(A ⊔ B),
      (∀ i : Fin 6, ∀ x, (c (Fin.castAdd 4 i)).val x = (a i).val x) ∧
      (∀ j : Fin 4, ∀ x, (c (Fin.natAdd 6 j)).val x = (b j).val x) := by
  let g := glue A B (separate A B ω hne ha hb)
  let v := (a.prod b).map g
  let f : Fin 6 ⊕ Fin 4 ≃ Fin (6+4) := finSumFinEquiv
  refine ⟨v.reindex f, ?_, ?_⟩
  · intro i x
    change ((v.reindex f) (f (Sum.inl i))).val x = _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    simp [v, g, glue, addMap]
  · intro j x
    change ((v.reindex f) (f (Sum.inr j))).val x = _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    simp [v, g, glue, addMap]

end Q473.SumTen
