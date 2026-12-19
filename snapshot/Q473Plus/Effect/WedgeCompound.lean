import Q473Plus.Effect.JacobianSearch
namespace Q473Plus.Effect.Payload
open Matrix Module Set exteriorPower
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n m k : ℕ}

def minorProjector (P : Matrix (Fin n) (Fin n) R) (σ : Fin k → Fin m → Fin n) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => (Matrix.of fun a b => P (σ i b) (σ j a)).det

theorem wedge_reconstruction (v : Fin n → M) (t : M →ₗ[R] (Fin n → R))
    (sec : ∀ y, ∑ i, t y i • v i = y)
    (e : Fin k ≃ powersetCard (Fin n) m) :
    ∀ y : ⋀[R]^m M, ∑ i, ((Pi.basisFun R (Fin n)).exteriorPower m).coord
      (e i) (exteriorPower.map m t y) • ιMulti_family R m v (e i) = y := by
  let b := Pi.basisFun R (Fin n)
  let q := b.constr R v
  have qt : q.comp t = LinearMap.id := by
    apply LinearMap.ext
    intro y
    change q (t y) = y
    simpa [q,b,Basis.constr_apply_fintype] using sec y
  intro y
  have h := congrArg (exteriorPower.map m q) ((b.exteriorPower m).sum_repr (exteriorPower.map m t y))
  rw [map_sum, ← LinearMap.comp_apply, ← exteriorPower.map_comp, qt, exteriorPower.map_id,
    LinearMap.id_apply] at h
  rw [e.sum_comp (fun s => ((Pi.basisFun R (Fin n)).exteriorPower m).coord
    s (exteriorPower.map m t y) • ιMulti_family R m v s)]
  simpa only [map_smul, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    show q ∘ b = v by ext i; simp [q], Basis.coord_apply, b] using h

theorem minor_projector_correct [IsDomain R] [Module.Invertible R (⋀[R]^m M)]
    (P : Matrix (Fin n) (Fin n) R) (v : Fin n → M) (t : M →ₗ[R] (Fin n → R))
    (sec : ∀ y, ∑ i, t y i • v i = y) (coeff : ∀ i j, t (v j) i = P i j)
    (σ : Fin k → Fin m → Fin n) (e : Fin k ≃ powersetCard (Fin n) m)
    (he : ∀ i j, σ i j = powersetCard.ofFinEmbEquiv.symm (e i) j) :
    LineProjector (minorProjector P σ) ∧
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
  refine ⟨dual_frame_projector s f ?_ recon line_swap,?_⟩
  · intro a ha
    apply (Module.Invertible.toModuleEnd_bijective R (⋀[R]^m M)).injective
    exact LinearMap.ext (fun x => (ha x).trans (zero_smul R x).symm)
  · obtain ⟨inj,rng⟩ := line_range s f recon
    rw [← rng]
    exact ⟨LinearEquiv.ofInjective _ inj⟩
end Q473Plus.Effect.Payload
