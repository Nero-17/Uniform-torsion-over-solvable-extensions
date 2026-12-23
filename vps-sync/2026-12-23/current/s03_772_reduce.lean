import Mathlib

open Filter Topology

namespace Reduce772

variable {p : ℕ} [Fact p.Prime] {U : Type*} [Group U]
abbrev M (R : Type*) := Matrix (Fin 4) (Fin 4) R

noncomputable def red (A : U →* (M ℤ_[p])ˣ) (n : ℕ) :
    U →* (M (ZMod (p ^ n)))ˣ :=
  let f : M ℤ_[p] →+* M (ZMod (p ^ n)) := (PadicInt.toZModPow n).mapMatrix
  (Units.map f.toMonoidHom).comp A

theorem reduction [TopologicalSpace U] (A : U →* (M ℤ_[p])ˣ)
    (hA : ∀ i j, Continuous fun x => (A x).val i j) (n : ℕ) :
    Finite (red A n).range ∧ Function.Surjective (red A n).rangeRestrict ∧
    (∀ [t : TopologicalSpace (red A n).range], Continuous (red A n).rangeRestrict) ∧
    (∀ x, x ∈ (red A n).rangeRestrict.ker ↔
      ∀ i j, PadicInt.toZModPow n ((A x).val i j) =
        (1 : M (ZMod (p ^ n))) i j) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  letI : NeZero (p ^ n) := ⟨(pow_pos hp n).ne'⟩
  refine ⟨by infer_instance, (red A n).rangeRestrict_surjective, ?_, ?_⟩
  · intro t
    apply continuous_iff_continuousAt.mpr
    intro x
    have h : ∀ᶠ y in 𝓝 x, ∀ i j,
        PadicInt.toZModPow n ((A y).val i j) =
        PadicInt.toZModPow n ((A x).val i j) := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      have he : 0 < (p : ℝ) ^ (-(n : ℤ)) := by positivity
      filter_upwards [((hA i j).continuousAt (x := x)).eventually
        (Metric.ball_mem_nhds _ he)] with y hy
      have hd : dist ((A y).val i j) ((A x).val i j) ≤ (p : ℝ) ^ (-(n : ℤ)) :=
        (Metric.mem_ball.mp hy).le
      rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
        ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hd
      exact hd
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with y hy
    apply Subtype.ext
    apply Units.ext
    exact Matrix.ext fun i j => (hy i j).symm
  · intro x
    rw [MonoidHom.mem_ker]
    constructor
    · intro hx i j
      exact congrArg (fun z : (red A n).range => z.val.val i j) hx
    · intro hx
      apply Subtype.ext
      apply Units.ext
      exact Matrix.ext hx

end Reduce772
