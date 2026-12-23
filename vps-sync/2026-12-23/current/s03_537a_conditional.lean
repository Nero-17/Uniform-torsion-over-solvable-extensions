import Q473Plus.IntegralExpFactor
import Q473Plus.NearIdentity

namespace Q473Plus.Paper537
open NormedSpace
variable {p n : ℕ} [Fact p.Prime]

/-- Coordinates B identify the small lattice with a free module inside T₀.
The depth-three bound on T₀ loses at most one power in these coordinates. -/
theorem lattice_depth {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    (B : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] V) (inj : Function.Injective B)
    (sandwich : ∀ v : V, ∃ w, B w = (p : ℤ_[p]) • v)
    (Y : V →ₗ[ℤ_[p]] V) (deep : ∀ v, ∃ w : V, Y v = (p : ℤ_[p])^3 • w)
    (Z : Matrix (Fin n) (Fin n) ℤ_[p])
    (coord : ∀ x, B (Z.mulVec x) = Y (B x)) :
    ∃ W, Z = (p : ℤ_[p])^2 • W := by
  have h (x : Fin n → ℤ_[p]) : ∃ y, Z.mulVec x = (p : ℤ_[p])^2 • y := by
    obtain ⟨v,hv⟩ := deep (B x)
    obtain ⟨w,hw⟩ := sandwich v
    refine ⟨w, inj ?_⟩
    rw [coord,hv,map_smul,hw,← mul_smul,pow_succ]
  choose w hw using fun j : Fin n => h (Pi.single j 1)
  refine ⟨Matrix.of fun i j => w j i, ?_⟩
  apply Matrix.ext
  intro i j
  have e := hw j
  rw [Matrix.mulVec_single_one] at e
  exact congrFun e i

/-- Work in the chosen lattice basis. The integral exponential factorization
uses the shifted factorial bound also at p = 2. -/
theorem difference_range {T : Type*} [NormedRing T] [NormedAlgebra ℚ_[p] T]
    [CompleteSpace T] (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* T)
    (cont : Continuous ι) (inj : Function.Injective ι)
    (Z M : Matrix (Fin n) (Fin n) ℤ_[p])
    (depth : ∃ W, Z = (p : ℤ_[p])^2 • W)
    (ball : ι Z ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (hexp : ι M = exp (ι Z)) :
    (∃ U : (Fin n → ℤ_[p]) ≃+ (Fin n → ℤ_[p]),
      (∀ x, ∃ y, U x - x = p • y) ∧ ∀ x, M.mulVec x - x = Z.mulVec (U x)) ∧
    Set.range (fun x => M.mulVec x - x) = Set.range Z.mulVec := by
  letI : CompactSpace (Matrix (Fin n) (Fin n) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → ℤ_[p]))
  obtain ⟨X,hX⟩ := integral_exp_factor ι cont Z depth ball
  obtain ⟨U,hU,hu⟩ := near_identity_action X
  have eq (x) : M.mulVec x - x = Z.mulVec (U x) := by
    rw [inj (hexp.trans hX),hU,Matrix.add_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_mulVec,add_sub_cancel_left]
  refine ⟨⟨U, fun x => ⟨_, hu x⟩, eq⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨U x,(eq x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨U.symm x, (eq (U.symm x)).trans (congrArg Z.mulVec (U.apply_symm_apply x))⟩

end Q473Plus.Paper537
