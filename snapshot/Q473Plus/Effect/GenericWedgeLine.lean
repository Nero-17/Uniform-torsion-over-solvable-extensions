import Q473Plus.Effect.CanonicalSearch
import Q473Plus.Effect.ChartWedge
import Q473Plus.Effect.DifferentialRank
namespace Q473Plus.Effect.Payload
open Matrix Module Set exteriorPower
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n m k : ℕ}

theorem minor_range
    (P : Matrix (Fin n) (Fin n) R) (v : Fin n → M) (t : M →ₗ[R] (Fin n → R))
    (sec : ∀ y, ∑ i, t y i • v i = y) (coeff : ∀ i j, t (v j) i = P i j)
    (σ : Fin k → Fin m → Fin n) (e : Fin k ≃ powersetCard (Fin n) m)
    (he : ∀ i j, σ i j = powersetCard.ofFinEmbEquiv.symm (e i) j) :
    Nonempty ((⋀[R]^m M) ≃ₗ[R] LinearMap.range (minorProjector P σ).mulVecLin) := by
  let s := fun i => ιMulti_family R m v (e i)
  let f := fun i => (((Pi.basisFun R (Fin n)).exteriorPower m).coord (e i)).comp
    (exteriorPower.map m t)
  have recon : ∀ y, ∑ i, f i y • s i = y := wedge_reconstruction v t sec e
  have eq : lineMatrix s f = minorProjector P σ := by
    ext i j
    simp only [lineMatrix,s,f,Matrix.of_apply,LinearMap.comp_apply,exteriorPower.basis_coord,
      ιMulti_family,exteriorPower.map_apply_ιMulti,ιMultiDual_apply_ιMulti,minorProjector]
    congr 1
    ext a b
    simp [Basis.coord_apply,coeff,he]
  rw [← eq]
  obtain ⟨inj,rng⟩ := line_range s f recon
  rw [← rng]
  exact ⟨LinearEquiv.ofInjective _ inj⟩

variable {K F : Type} [Field K] [Field F] [CharZero K] [Algebra K F]

theorem generic_minor_line (h : Algebra.trdeg K F = m)
    (P : Matrix (Fin n) (Fin n) F)
    (q : (Fin n → F) →ₗ[F] KaehlerDifferential K F)
    (t : KaehlerDifferential K F →ₗ[F] (Fin n → F)) (sec : q.comp t = LinearMap.id)
    (coeff : ∀ i j, t (q (Pi.single j 1)) i = P i j) :
    LineProjector (minorProjector P (subsetRows n m)) := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K F
  have card : Cardinal.mk (Fin m) = Cardinal.mk B := by
    rw [hB.cardinalMk_eq_trdeg, h]
    simp
  obtain ⟨e⟩ := Cardinal.eq.mp card
  obtain ⟨b, _⟩ := Atlas.differential_basis (hB.comp_equiv e)
  let _ : Module.Invertible F (⋀[F]^m (KaehlerDifferential K F)) :=
    Module.Invertible.congr (wedgeFrame b)
  refine (minor_projector_correct P (fun i => q (Pi.single i 1)) t ?_ coeff
    (subsetRows n m) (subsetNumbering n m) (fun _ _ => rfl)).1
  intro y
  simp_rw [← map_smul,← map_sum]
  have eq : ∑ i, t y i • Pi.single i (1 : F) = t y := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact LinearMap.congr_fun sec y

theorem coordinate_section (v : Fin n → M) (t : M →ₗ[R] (Fin n → R))
    (sec : ∀ y, ∑ i, t y i • v i = y) :
    ∃ q : (Fin n → R) →ₗ[R] M, q.comp t = LinearMap.id ∧
      ∀ i, q (Pi.single i 1) = v i := by
  let b := Pi.basisFun R (Fin n)
  let q := b.constr R v
  refine ⟨q,?_,?_⟩
  · apply LinearMap.ext
    intro y
    change q (t y) = y
    simpa [q,b,Basis.constr_apply_fintype] using sec y
  · intro i
    simpa [b] using (show q (b i) = v i by simp [q])
end Q473Plus.Effect.Payload
