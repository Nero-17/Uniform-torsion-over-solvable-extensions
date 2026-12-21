import RepNativeLine
namespace Q473Plus.Lie.Grid.Model
open Greenberg Greenberg.RawOps Q473Plus.Effect.Atlas Matrix NormedSpace

theorem rep_native_truncate {p l k : ℕ} [Fact p.Prime] (h : l ≤ k) (x : ℤ_[p]) :
    PadicInt.toZModPow l x = ((PadicInt.toZModPow k x).val : ZMod (p^l)) := by
  let u := (PadicInt.toZModPow k x).val
  have high : (p : ℤ_[p])^k ∣ x - (u : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero, map_natCast]
    exact (ZMod.natCast_zmod_val _).symm
  have low := (pow_dvd_pow (p : ℤ_[p]) h).trans high
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero, map_natCast] at low
  exact low

theorem greenberg_native_no_line_actual {p d r : ℕ} [Fact p.Prime] {T K H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [Field K] [Algebra ℚ_[p] K] [CharZero K] [IsAlgClosed K] [Group H]
    (rank : r ≤ d^2)
    (ι : Mat d p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n) (c : ℕ)
    (x : RepVar r d → ℤ_[p])
    (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ vectorAt x i)
    (π : (Mat d p)ˣ →* H) (U D : Subgroup (Mat d p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat d p)ˣ, (∃ z : Mat d p, (u : Mat d p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat d p)ˣ, (∃ z : Mat d p, (u : Mat d p)-(g : Mat d p) =
      (p : ℤ_[p])^n • z) → π u = π g)
    (logs : ∀ g ∈ U, ∃ w : Fin r → ℤ_[p], ∃ X : Mat d p, repLin (matrices x) w = (p : ℤ_[p])^c • X ∧
      (∃ a : Mat d p, X = (p : ℤ_[p])^2 • a) ∧ exp (ι X) = ι (g : Mat d p))
    (j : ℤ_[p] →+* K) (hj : Function.Injective j)
    (E : T →+* Module.End K (Fin d → K))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap K (Module.End K (Fin d → K)) (algebraMap ℚ_[p] K z))
    (compat : ∀ X w, E (ι X) w = X.map j *ᵥ w)
    (forbid : ∀ W : Subgroup (Mat d p)ˣ, W ≤ D → W.map π = U.map π →
      ∀ x : Fin d → K, x ≠ 0 → ¬ ∀ g ∈ W, ∃ z : K, (g : Mat d p).map j *ᵥ x = z • x) :
    ¬ ∀ f ∈ repSystem r d (d^2), MvPolynomial.eval₂Hom
      (Int.castRingHom (ZMod (p ^ (greenbergRepBound d * (n+c)))))
      (fun i => PadicInt.toZModPow (greenbergRepBound d * (n+c)) (x i)) (poly id f) = 0 := by
  have bound : greenbergPrecision (repSystem r d (d^2)) ≤ greenbergRepBound d :=
    treeRepBound_le (fun k => generic_minors (RepVar k d)) rank
  have pos := lt_of_lt_of_le (greenbergPrecision_spec (repSystem r d (d^2))).1 bound
  have le : n+c ≤ greenbergRepBound d * (n+c) := Nat.le_mul_of_pos_left _ pos
  exact greenberg_native_no_line rank ι cont inj small hn c
    (fun i => PadicInt.toZModPow (greenbergRepBound d * (n+c)) (x i)) x
    (fun i => rep_native_truncate le (x i)) prim π U D sub dev red logs j hj E scalar compat forbid

end Q473Plus.Lie.Grid.Model

