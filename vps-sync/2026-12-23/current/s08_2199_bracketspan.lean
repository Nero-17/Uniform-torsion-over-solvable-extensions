import Mathlib

namespace Q473.Logs2199

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (B : V →ₗ[R] V →ₗ[R] V) (ℓ : R)

def derived (L : Submodule R V) : Submodule R V :=
  Submodule.span R {z | ∃ x ∈ L, ∃ y ∈ L, B x y = z}

end Q473.Logs2199

open scoped Pointwise

namespace Q473.CE74.Layer2199

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- The denominator is pulled back along the inclusion of the current layer. -/
noncomputable abbrev nextLayer (D : Submodule ℤ_[p] M) (a : ℕ) :
    Submodule ℤ_[p] ↥((p : ℤ_[p]) ^ a • D) :=
  ((p : ℤ_[p]) ^ (a + 1) • D).comap ((p : ℤ_[p]) ^ a • D).subtype

end Q473.CE74.Layer2199

namespace Q473.BracketSpan2199
open Q473.Logs2199 Q473.CE74.Layer2199
noncomputable section
variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
variable (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (L : Submodule ℤ_[p] V) (a : ℕ)

abbrev Q := ↥((p : ℤ_[p]) ^ a • derived B L) ⧸ nextLayer (derived B L) a
abbrev Idx := ℤ_[p] × ↥L × ↥L

def scale : derived B L →ₗ[ℤ_[p]] ↥((p : ℤ_[p]) ^ a • derived B L) where
  toFun z := ⟨(p : ℤ_[p]) ^ a • z.val,
    (Submodule.mem_smul_pointwise_iff_exists _ _ (derived B L)).mpr ⟨_, z.property, rfl⟩⟩
  map_add' x y := Subtype.ext (smul_add _ x.val y.val)
  map_smul' c x := Subtype.ext (smul_comm ((p : ℤ_[p]) ^ a) c x.val)

def project : derived B L →ₗ[ℤ_[p]] Q B L a :=
  (nextLayer (derived B L) a).mkQ.comp (scale B L a)

def b (i : Idx L) : Q B L a :=
  project B L a ⟨B i.2.1.val i.2.2.val,
    Submodule.subset_span ⟨_, i.2.1.property, _, i.2.2.property, rfl⟩⟩

theorem bracketspan (x : Q B L a) :
    ∃ (s : List (Idx L)) (r : Idx L → ℤ_[p]), x = (s.map fun i => r i • b B L a i).sum := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    obtain ⟨d, hd, he⟩ :=
      (Submodule.mem_smul_pointwise_iff_exists y.val ((p : ℤ_[p]) ^ a) (derived B L)).mp y.property
    have ey : y = scale B L a ⟨d, hd⟩ := Subtype.ext he.symm
    rw [ey]
    let term : Idx L → Q B L a := fun i => i.1 • b B L a i
    have rep : ∀ (c : ℤ_[p]), ∃ s : List (Idx L),
        c • project B L a ⟨d, hd⟩ = (s.map term).sum := by
      unfold derived at hd
      refine Submodule.span_induction (p := fun z hz => ∀ c : ℤ_[p],
        ∃ s : List (Idx L), c • project B L a ⟨z, hz⟩ = (s.map term).sum) ?_ ?_ ?_ ?_ hd
      · rintro _ ⟨u, hu, v, hv, rfl⟩ c
        exact ⟨[(c, ⟨u, hu⟩, ⟨v, hv⟩)], (add_zero _).symm⟩
      · intro c
        refine ⟨[], ?_⟩
        change c • project B L a 0 = 0
        rw [map_zero, smul_zero]
      · intro u v hu hv iu iv c
        obtain ⟨s, hs⟩ := iu c
        obtain ⟨t, ht⟩ := iv c
        refine ⟨s ++ t, ?_⟩
        change c • project B L a (⟨u, hu⟩ + ⟨v, hv⟩) = _
        rw [map_add, smul_add, hs, ht, List.map_append, List.sum_append]
      · intro k u hu ih c
        change ∃ s : List (Idx L), c • project B L a (k • ⟨u, hu⟩) = (s.map term).sum
        rw [map_smul, smul_smul]
        exact ih (c * k)
    obtain ⟨s, hs⟩ := rep 1
    rw [one_smul] at hs
    exact ⟨s, fun i => i.1, hs⟩

end
end Q473.BracketSpan2199
