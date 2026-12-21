import Tate90H3

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

abbrev frame102N3 := Standard A.dim ≃+ ↥(division A.Points 3)
noncomputable abbrev image102N3 := (geo7Rep A (geo12Frame A h)).range

theorem finite102N3 : Finite (image102N3 A h) := by
  classical
  unfold image102N3
  infer_instance

theorem kernel102N3 :
    (geo7Rep A (geo12Frame A h)).ker = metricLevelStabilizer A 3 :=
  geo7_kernel A (geo12Frame A h)

noncomputable def auto102N3 (q : image102N3 A h) : AddAut (Standard A.dim) where
  toEquiv := q.val
  map_add' x y := by
    obtain ⟨σ, hσ⟩ := q.property
    rw [← hσ]
    apply (geo12Frame A h).injective
    rw [map_add (geo12Frame A h)]
    apply Subtype.ext
    change (geo12Frame A h (geo7Perm A (geo12Frame A h) σ (x + y))).val =
      (geo12Frame A h (geo7Perm A (geo12Frame A h) σ x)).val +
      (geo12Frame A h (geo7Perm A (geo12Frame A h) σ y)).val
    rw [geo7_apply, geo7_apply, geo7_apply, map_add]
    exact smul_add σ _ _

noncomputable def action102N3 : MulAction (image102N3 A h) (frame102N3 A) where
  smul q n := (n.trans (geo12Frame A h).symm).trans
    ((auto102N3 A h q).trans (geo12Frame A h))
  one_smul n := by
    apply AddEquiv.ext
    intro x
    exact (geo12Frame A h).apply_symm_apply (n x)
  mul_smul q r n := by
    apply AddEquiv.ext
    intro x
    change geo12Frame A h (q.val (r.val ((geo12Frame A h).symm (n x)))) =
      geo12Frame A h (q.val ((geo12Frame A h).symm
        (geo12Frame A h (r.val ((geo12Frame A h).symm (n x))))))
    rw [AddEquiv.symm_apply_apply]

theorem point102N3 (σ : Field.absoluteGaloisGroup K) (n : frame102N3 A)
    (x : Standard A.dim) :
    letI := action102N3 A h
    (((geo7Rep A (geo12Frame A h)).rangeRestrict σ • n) x).val = σ • (n x).val := by
  letI := action102N3 A h
  change (geo12Frame A h (geo7Perm A (geo12Frame A h) σ
    ((geo12Frame A h).symm (n x)))).val = _
  rw [geo7_apply, AddEquiv.apply_symm_apply]

theorem twist102N3 {L : Type*} [MulAction (image102N3 A h) L]
    (w : AddAut (Standard A.dim) → L) :
    (∀ q : image102N3 A h, ∀ i : AddAut (Standard A.dim), w ((auto102N3 A h q).symm.trans i) = q • w i) ↔
    (∀ (σ : Field.absoluteGaloisGroup K) (g : AddAut (Standard A.dim)),
      (∀ x, (geo12Frame A h (g x)).val = σ • (geo12Frame A h x).val) →
      ∀ i : AddAut (Standard A.dim), w (g.symm.trans i) = (geo7Rep A (geo12Frame A h)).rangeRestrict σ • w i) := by
  constructor
  · intro ht σ g hg i
    have eq : g = auto102N3 A h ((geo7Rep A (geo12Frame A h)).rangeRestrict σ) := by
      apply AddEquiv.ext
      intro x
      apply (geo12Frame A h).injective
      exact Subtype.ext ((hg x).trans (geo7_apply A (geo12Frame A h) σ x).symm)
    rw [eq]
    exact ht _ i
  · intro ht q i
    obtain ⟨σ, hσ⟩ := q.property
    have eq : (geo7Rep A (geo12Frame A h)).rangeRestrict σ = q := Subtype.ext hσ
    rw [← eq]
    exact ht σ (auto102N3 A h ((geo7Rep A (geo12Frame A h)).rangeRestrict σ)) (geo7_apply A (geo12Frame A h) σ) i

end Q473Plus.Cad.Fiber7
