import Tate102N3

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (h : GeometricUniformisation)

theorem native3_fixed (σ : Field.absoluteGaloisGroup K) (n : frame102N3 A) :
    letI := action102N3 A h
    (geo7Rep A (geo12Frame A h)).rangeRestrict σ • n = n ↔
      σ ∈ metricLevelStabilizer A 3 := by
  letI := action102N3 A h
  rw [metric_marking_fixed A 3 n σ]
  constructor
  · intro he x
    exact (point102N3 A h σ n x).symm.trans
      (congrArg (fun m : frame102N3 A => (m x).val) he)
  · intro he
    apply AddEquiv.ext
    intro x
    exact Subtype.ext ((point102N3 A h σ n x).trans (he x))

theorem native3_free (q : image102N3 A h) (n : frame102N3 A) :
    letI := action102N3 A h
    q • n = n ↔ q = 1 := by
  letI := action102N3 A h
  obtain ⟨σ, hσ⟩ := q.property
  have eq : (geo7Rep A (geo12Frame A h)).rangeRestrict σ = q := Subtype.ext hσ
  rw [← eq, native3_fixed A h σ n, ← kernel102N3 A h, MonoidHom.mem_ker]
  exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

noncomputable def native3_quotient :
    (Field.absoluteGaloisGroup K ⧸ (geo7Rep A (geo12Frame A h)).ker) ≃*
      image102N3 A h :=
  QuotientGroup.quotientKerEquivRange (geo7Rep A (geo12Frame A h))

theorem native3_finite :
    Finite (Field.absoluteGaloisGroup K ⧸ (geo7Rep A (geo12Frame A h)).ker) := by
  letI := finite102N3 A h
  exact Finite.of_equiv _ (native3_quotient A h).symm.toEquiv

theorem native3_quotient_fixed
    (q : Field.absoluteGaloisGroup K ⧸ (geo7Rep A (geo12Frame A h)).ker)
    (n : frame102N3 A) :
    letI := action102N3 A h
    native3_quotient A h q • n = n ↔ q = 1 := by
  letI := action102N3 A h
  rw [native3_free A h, ← map_one (native3_quotient A h)]
  exact (native3_quotient A h).injective.eq_iff

theorem native3_quotient_point (σ : Field.absoluteGaloisGroup K)
    (n : frame102N3 A) (x : Standard A.dim) :
    letI := action102N3 A h
    ((native3_quotient A h (QuotientGroup.mk σ) • n) x).val = σ • (n x).val :=
  point102N3 A h σ n x

end Q473Plus.Cad.Fiber7
