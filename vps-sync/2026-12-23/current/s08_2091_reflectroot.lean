import Mathlib

namespace Q473.ReflectRoot2091
open Polynomial

/-- Works for any injective coefficient map, in particular the map from
the single localization supplied by liftMono. -/
theorem reflectRoot {R K L ι : Type*} [CommRing R] [Field K] [Field L] [Algebra K L]
    (j : R →+* K) (hj : Function.Injective j) (α : L)
    (g : R[X]) (hg : g.Monic) (hm : g.map j = minpoly K α)
    (e : ι → R[X]) :
    let c := (algebraMap K L).comp j
    let x := fun i => AdjoinRoot.mk g (e i)
    let y := fun i => (e i).eval₂ c α
    ∃ ψ : AdjoinRoot g →+* L, Function.Injective ψ ∧
      ψ.comp (AdjoinRoot.of g) = c ∧ ψ (AdjoinRoot.root g) = α ∧
      (∀ i, ψ (x i) = y i) ∧
      (∀ P Q : MvPolynomial ι R, MvPolynomial.eval₂Hom c y P = MvPolynomial.eval₂Hom c y Q →
        MvPolynomial.eval₂Hom (AdjoinRoot.of g) x P =
          MvPolynomial.eval₂Hom (AdjoinRoot.of g) x Q) ∧
      (∀ i k, y i * y k = 1 → x i * x k = 1) := by
  let c := (algebraMap K L).comp j
  let x := fun i => AdjoinRoot.mk g (e i)
  let y := fun i => (e i).eval₂ c α
  have ev (p : R[X]) : p.eval₂ c α = aeval α (p.map j) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hz : g.eval₂ c α = 0 := by rw [ev, hm, minpoly.aeval]
  let ψ := AdjoinRoot.lift c α hz
  have hc : ψ.comp (AdjoinRoot.of g) = c := AdjoinRoot.lift_comp_of hz
  have hr : ψ (AdjoinRoot.root g) = α := AdjoinRoot.lift_root hz
  have value (p : R[X]) : ψ (AdjoinRoot.mk g p) = p.eval₂ c α := by
    have hp : aeval (AdjoinRoot.root g) p = AdjoinRoot.mk g p := by rw [AdjoinRoot.aeval_eq]
    rw [← hp]
    change ψ (p.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g)) = _
    rw [Polynomial.hom_eval₂, hc, hr]
  have inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro z h
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hg]
    apply Polynomial.map_injective _ hj
    rw [map_modByMonic _ hg, Polynomial.map_zero,
      modByMonic_eq_zero_iff_dvd (hg.map _), hm]
    apply minpoly.dvd
    rw [value, ev] at h
    exact h
  have xy : (fun i => ψ (x i)) = y := funext fun i => value (e i)
  refine ⟨ψ, inj, hc, hr, fun i => value (e i), ?_, ?_⟩
  · intro P Q h
    apply inj
    change ψ (MvPolynomial.eval₂Hom (AdjoinRoot.of g) x P) =
      ψ (MvPolynomial.eval₂Hom (AdjoinRoot.of g) x Q)
    rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom, hc, xy]
    exact h
  · intro i k h
    apply inj
    change ψ (x i * x k) = ψ 1
    rw [_root_.map_mul, _root_.map_one]
    exact (congrArg₂ (· * ·) (value (e i)) (value (e k))).trans h

end Q473.ReflectRoot2091
