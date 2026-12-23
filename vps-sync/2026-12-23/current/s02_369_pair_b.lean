import Mathlib

namespace Q473.CE74.R369B

variable {R K V ι : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [Fintype ι]

/-- Encode sublattices by subsets of the finite coefficient quotient. -/
theorem finite_interval (F : (ι → R) →ₗ[R] V) (p : R) (c : ℕ)
    [Finite (R ⧸ Ideal.span ({p ^ c} : Set R))] :
    Set.Finite {L : Submodule R V | L ≤ F.range ∧
      ∀ x ∈ F.range, p ^ c • x ∈ L} := by
  classical
  let I := Ideal.span ({p ^ c} : Set R)
  let q : (ι → R) → (ι → (R ⧸ I)) := fun a i => Ideal.Quotient.mk I (a i)
  let code := fun L : Submodule R V => q '' {a | F a ∈ L}
  have lift : ∀ L M : Submodule R V, L ≤ F.range →
      (∀ x ∈ F.range, p ^ c • x ∈ M) → code L = code M → L ≤ M := by
    intro L M hL hM e x hx
    obtain ⟨a, rfl⟩ := hL hx
    have ha : q a ∈ code M := e ▸ (show q a ∈ code L from ⟨a, hx, rfl⟩)
    obtain ⟨b, hb, eb⟩ := ha
    have hd (i : ι) : ∃ t, a i - b i = p ^ c * t := by
      apply Ideal.mem_span_singleton.mp
      exact Ideal.Quotient.eq.mp (congrFun eb.symm i)
    choose t ht using hd
    have he : a - b = p ^ c • t := funext ht
    have hm := hM (F t) ⟨t, rfl⟩
    rw [← map_smul, ← he, map_sub] at hm
    simpa using M.add_mem hm (show F b ∈ M from hb)
  have : Finite (R ⧸ I) := by unfold I; infer_instance
  let S := {L : Submodule R V | L ≤ F.range ∧ ∀ x ∈ F.range, p ^ c • x ∈ L}
  refine Set.finite_coe_iff.mp (Finite.of_injective (fun L : S => code L.val) ?_)
  rintro ⟨L,hL⟩ ⟨M,hM⟩ e
  apply Subtype.ext
  exact le_antisymm (lift L M hL.1 hM.2 e) (lift M L hM.1 hL.2 e.symm)

/-- A full lattice is presented by finite generators spanning over the field.
The bracket is only required to be defined over the field. -/
theorem common_lattice (B : V →ₗ[K] V →ₗ[K] V)
    (perfect : Submodule.span K (Set.range fun z : V × V => B z.1 z.2) = ⊤)
    (P : Submodule R V) (v : ι → V) (hv : ∀ i, v i ∈ P)
    (full : Submodule.span K (Set.range v) = ⊤)
    (p : R) (c : ℕ) (hp : algebraMap R K p ≠ 0) :
    ∃ D : Submodule R V, D.FG ∧ Submodule.span K (D : Set V) = ⊤ ∧
      ∀ L : Submodule R V, (∀ x ∈ P, p ^ c • x ∈ L) →
        D ≤ Submodule.span R {z | ∃ x ∈ L, ∃ y ∈ L, B x y = z} := by
  let w : ι → V := fun i => p ^ c • v i
  let g : ι × ι → V := fun z => B (w z.1) (w z.2)
  let D := Submodule.span R (Set.range g)
  refine ⟨D, Submodule.fg_span (Set.finite_range g), ?_, ?_⟩
  · let U := Submodule.span K (D : Set V)
    have extend (A : Submodule K V) (h : ∀ i, w i ∈ A) : ∀ x : V, x ∈ A := by
      have le : Submodule.span K (Set.range v) ≤ A := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        have hi := h i
        change p ^ c • v i ∈ A at hi
        rw [← IsScalarTower.algebraMap_smul K (p ^ c) (v i), map_pow] at hi
        simpa [smul_smul, inv_mul_cancel₀ (pow_ne_zero c hp)] using
          A.smul_mem ((algebraMap R K p ^ c)⁻¹) hi
      rw [full] at le
      exact fun x => le (by simp)
    apply top_unique
    rw [← perfect]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩, rfl⟩
    change B x y ∈ U
    refine extend (U.comap (B.flip y)) ?_ x
    intro i
    change B (w i) y ∈ U
    refine extend (U.comap (B (w i))) ?_ y
    intro j
    exact Submodule.subset_span (show g (i,j) ∈ D from
      Submodule.subset_span ⟨(i,j), rfl⟩)
  · intro L h
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact Submodule.subset_span ⟨w i, h _ (hv i), w j, h _ (hv j), rfl⟩

end Q473.CE74.R369B
