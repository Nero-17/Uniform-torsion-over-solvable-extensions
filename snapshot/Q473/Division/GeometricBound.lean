import Q473.Division.VarietyBound
import Q473.Division.DivisionFields
import Q473.Variety.Exact

/-! # Rasmussen–Tamagawa on actual geometric points -/

noncomputable section
namespace Q473.Division
open Q473.Variety

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (p : ℕ) [Fact p.Prime]

/-- The first torsion layer contains a nonzero point for every prime. -/
theorem nonzero_prime_point (hg : 0 < A.dim)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle)) :
    ∃ x : A.Points, x ≠ 0 ∧ p • x = 0 := by
  have hp := (Fact.out : p.Prime)
  let F := A.divisionEquiv ι e p hp.pos
  let x : ↥(Q473.Main.division A.Points p) := F.symm (fun _ => 1)
  refine ⟨x.val, ?_, x.property⟩
  intro h
  have hx : x = 0 := Subtype.ext h
  have he : F x = 0 := by rw [hx, map_zero]
  have hzero : (fun _ : Fin (2 * A.dim) => (1 : ZMod p)) = 0 :=
    (F.apply_symm_apply _).symm.trans he
  exact one_ne_zero (congrFun hzero ⟨0, Nat.mul_pos (by decide) hg⟩)

theorem geometric_rasmussen_tamagawa
    (hg : 0 < A.dim) (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (primeBound lombardo : ℕ → ℕ → ℕ)
    (hprime : NoGeometricCMFactor A → ∀ x : A.Points, x ≠ 0 → p • x = 0 →
      (∃ h, ∀ s ∈ Subgroup.derivedSeries (Field.absoluteGaloisGroup K) h, s • x = x) →
        p ≤ primeBound A.dim d)
    {D : Type*} [Group D] [TopologicalSpace D] [T1Space D]
    (ρ : Field.absoluteGaloisGroup K →* D) (hρ : Continuous ρ)
    (red : ρ.range → Fin ((2 * A.dim)^2) → Fin ((2 * A.dim)^2) → ZMod 3)
    (hred : Function.Injective red)
    (himage : ImageGeometry A p ρ.ker)
    (hLombardo : LombardoOnImages A p lombardo)
    (hp : RasmussenTamagawaCondition A p) :
    p ≤ divisionPrimeBound A.dim d (3 ^ (((2 * A.dim)^2)^2))
      (primeBound A.dim d) lombardo := by
  have hfin (n : ℕ) : Finite (geomLayer A.Points p n) :=
    (A.division_card_eq ι e (p^(n+1)) (pow_pos (Fact.out : p.Prime).pos _)).1
  exact variety_rasmussen_tamagawa A p d hd primeBound lombardo hfin
    A.point_stabilizer_isOpen (nonzero_prime_point A p hg ι e) hprime ρ hρ red hred
    himage hLombardo hp

end Q473.Division
