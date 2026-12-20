import RepNative
import ExactJoinLie19NoLineDetect
namespace Q473Plus.Lie.Grid.Model
open Greenberg Greenberg.RawOps Q473Plus.Effect.Atlas Matrix NormedSpace

theorem greenberg_native_no_line {p d r : ℕ} [Fact p.Prime] {T K H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [Field K] [Algebra ℚ_[p] K] [CharZero K] [IsAlgClosed K] [Group H]
    (rank : r ≤ d^2)
    (ι : Mat d p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat d p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    {n : ℕ} (hn : 2 ≤ n) (c : ℕ)
    (a : RepVar r d → ZMod (p ^ (greenbergRepBound d * (n+c))))
    (x : RepVar r d → ℤ_[p])
    (res : ∀ i, PadicInt.toZModPow (n+c) (x i) = ((a i).val : ZMod (p^(n+c))))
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
      a (poly id f) = 0 := by
  intro ha
  obtain ⟨z,hz,comm,van⟩ := greenberg_rep_native (p := p) (c := c) rank hn a ha

  have close : ∀ i, (p : ℤ_[p])^(n+c) ∣ z i - x i := by
    intro i
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero]
    exact (hz i).trans (res i).symm
  have near : ∀ i, (p : ℤ_[p])^(n+c) ∣ vectorAt x i - vectorAt z i :=
    fun i => dvd_sub_comm.mp (close (.inr (.inr i)))
  have hw := primitive_lift_ne_zero j hj (show 0 < n+c by omega) prim near
  letI : CompactSpace (Mat d p) := isCompact_univ_iff.mp
    (Submodule.isCompact_of_fg (show (⊤ : Submodule ℤ_[p] (Mat d p)).FG from
      Module.Finite.fg_top))
  refine integral_line_false ι cont inj small hn c (Pi.basisFun ℤ_[p] (Fin r))
    (repLin (matrices x)) (repLin (matrices z)) ?_ π U D sub dev red logs E scalar ?_
    (op (evRep z) repB) comm (d^2) _ hw ?_
  · intro i
    rw [Pi.basisFun_apply, repLin_single, repLin_single]
    exact mat_sub_eq_pow_smul (fun u v => close (.inr (.inl (i,u,v))))
  · simpa only [compat] using forbid
  · intro y hy
    rw [compat]
    exact map_mulVec_eq_zero j _ _ (van y hy)
end Q473Plus.Lie.Grid.Model

