import RepNativeActual
import ActualReduction
namespace Q473Plus.Lie.Grid.Model
open Greenberg Greenberg.RawOps Q473Plus.Effect.Atlas Matrix NormedSpace

theorem greenberg_rep_quotient_detect {p d r : ℕ} [Fact p.Prime] {T K : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [Field K] [Algebra ℚ_[p] K] [CharZero K] [IsAlgClosed K]
    (rank : r ≤ d^2)
    (ι : Mat d p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n) (c : ℕ)
    (x : RepVar r d → ℤ_[p])
    (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ vectorAt x i)
    (U : Subgroup (Mat d p)ˣ)
    (logs : ∀ g ∈ U, ∃ w : Fin r → ℤ_[p], ∃ X : Mat d p, repLin (matrices x) w = (p : ℤ_[p])^c • X ∧
      (∃ a : Mat d p, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (g : Mat d p))
    (j : ℤ_[p] →+* K) (hj : Function.Injective j)
    (E : T →+* Module.End K (Fin d → K))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap K (Module.End K (Fin d → K)) (algebraMap ℚ_[p] K z))
    (compat : ∀ X w, E (ι X) w = X.map j *ᵥ w)
    (rep : ∀ u v, repLin (matrices x) (op (evRep x) repB u v) =
      repLin (matrices x) u * repLin (matrices x) v -
      repLin (matrices x) v * repLin (matrices x) u)
    (forbid : let π := Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix
      (m := Fin d)).toMonoidHom;
      ∀ W : Subgroup (Mat d p)ˣ, U.map π ≤ W.map π →
      ∀ x : Fin d → K, x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : K, (g : Mat d p).map j *ᵥ x = z • x) :
    ∃ i, ∃ y ∈ layer (op (evRep x) repB) ⊤ (d^2),
      ¬ (p : ℤ_[p])^(greenbergRepBound d*(n+c)) ∣ (repLin (matrices x) y *ᵥ vectorAt x) i := by
  let π := Units.map ((PadicInt.toZModPow (p := p) n).mapMatrix (m := Fin d)).toMonoidHom
  have red : ∀ u g : (Mat d p)ˣ, (∃ z : Mat d p, (u : Mat d p)-(g : Mat d p) =
      (p : ℤ_[p])^n • z) → π u = π g := by
    rintro u g ⟨z,hz⟩
    apply Units.ext
    apply Matrix.ext
    intro i l
    change PadicInt.toZModPow n (u.val i l) = PadicInt.toZModPow n (g.val i l)
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton]
    exact ⟨z i l, congrArg (fun m : Mat d p => m i l) hz⟩
  have bad := greenberg_native_no_line_actual rank ι cont inj small hn c x prim π U ⊤
    le_top (fun _ _ => by simp) red logs j hj E scalar compat
    (fun W _ eq => forbid W eq.ge)
  by_contra! deep
  apply bad
  apply (actual_system_zero_iff (k := greenbergRepBound d*(n+c)) x (repSystem r d (d^2))).mp
  apply (repSystem_iff x (d^2) (fun a => (p : ℤ_[p])^(greenbergRepBound d*(n+c)) ∣ a)).mpr
  constructor
  · intro i l u v
    rw [(rep_relation x).mpr rep i l u v]
    exact dvd_zero _
  · intro w hw i
    exact deep i _ (word_mem (evRep x) repB (d^2) w hw)

end Q473Plus.Lie.Grid.Model

