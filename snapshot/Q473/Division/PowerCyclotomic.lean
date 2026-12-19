import Q473.Division.CanonicalCyclotomic
import Q473.Division.CyclotomicTower

namespace Q473.Division

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- The character of the action on the roots of unity of order dividing p^(n+1). -/
noncomputable def powerCyclotomic (n : ℕ) :
    Field.absoluteGaloisGroup K →* (ZMod (p^(n+1)))ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure K)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) (p^(n+1)))).comp
      (MulSemiringAction.toRingAut (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
        (AlgebraicClosure K))

theorem powerCyclotomic_mod (n : ℕ) :
    (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))).comp (powerCyclotomic K p n) =
      primeCyclotomic K p := by
  apply MonoidHom.ext
  intro σ
  apply Units.ext
  rw [MonoidHom.comp_apply, ZMod.unitsMap_val]
  let g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ
  have hc := HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) p
  have hn := HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) (p^(n+1))
  change (ZMod.cast (modularCyclotomicCharacter (AlgebraicClosure K) hn g.toRingEquiv).val :
    ZMod p) = (modularCyclotomicCharacter (AlgebraicClosure K) hc g.toRingEquiv).val
  apply modularCyclotomicCharacter.unique (AlgebraicClosure K) hc g.toRingEquiv
  intro t ht
  rw [ZMod.cast_eq_val, ZMod.val_natCast]
  have ht' : t ∈ rootsOfUnity (p^(n+1)) (AlgebraicClosure K) :=
    rootsOfUnity_le_of_dvd (dvd_pow_self p (Nat.succ_ne_zero n)) ht
  exact (modularCyclotomicCharacter.spec (AlgebraicClosure K) hn g.toRingEquiv ht').trans
    (pow_eq_pow_mod _ ((mem_rootsOfUnity' p t).mp ht))

theorem mem_ker_powerCyclotomic_iff (n : ℕ) (σ : Field.absoluteGaloisGroup K) :
    σ ∈ (powerCyclotomic K p n).ker ↔ ∀ ζ : AlgebraicClosure K, ζ ^ (p^(n+1)) = 1 →
      (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ) ζ = ζ := by
  let : Fact (1 < p^(n+1)) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.succ_ne_zero n)⟩
  let g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ
  have hc := HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure K) (p^(n+1))
  change modularCyclotomicCharacter (AlgebraicClosure K) hc g.toRingEquiv = 1 ↔
    ∀ ζ : AlgebraicClosure K, ζ ^ (p^(n+1)) = 1 → g ζ = ζ
  constructor
  · intro h ζ hζ
    have hspec := modularCyclotomicCharacter.spec (AlgebraicClosure K) hc g.toRingEquiv
      (rootsOfUnity.mkOfPowEq ζ hζ).property
    rw [h, Units.val_one, ZMod.val_one, pow_one] at hspec
    exact hspec
  · intro h
    apply Units.ext
    symm
    apply modularCyclotomicCharacter.unique (AlgebraicClosure K) hc g.toRingEquiv (c := 1)
    intro t ht
    rw [ZMod.val_one, pow_one]
    exact h t ((mem_rootsOfUnity' (p^(n+1)) t).mp ht)

theorem powerCyclotomic_antitone : Antitone fun n => (powerCyclotomic K p n).ker := by
  intro m n h σ hσ
  apply (mem_ker_powerCyclotomic_iff K p m σ).mpr
  intro ζ hζ
  apply (mem_ker_powerCyclotomic_iff K p n σ).mp hσ ζ
  obtain ⟨d, hd⟩ := pow_dvd_pow p (Nat.succ_le_succ h)
  rw [hd, pow_mul, hζ, one_pow]

theorem ker_powerCyclotomic_eq_fixingSubgroup (n : ℕ) :
    (powerCyclotomic K p n).ker =
      (IntermediateField.adjoin K {ζ : AlgebraicClosure K | ζ ^ (p^(n+1)) = 1}).fixingSubgroup := by
  apply Subgroup.ext
  intro σ
  rw [mem_ker_powerCyclotomic_iff, IntermediateField.mem_fixingSubgroup_iff]
  exact (IntermediateField.forall_mem_adjoin_smul_eq_self_iff K
    (S := {ζ : AlgebraicClosure K | ζ ^ (p^(n+1)) = 1})
    (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from σ)).symm

theorem powerCyclotomic_closed (n : ℕ) :
    IsClosed ((powerCyclotomic K p n).ker : Set (Field.absoluteGaloisGroup K)) := by
  rw [ker_powerCyclotomic_eq_fixingSubgroup]
  exact InfiniteGalois.fixingSubgroup_isClosed _

end Q473.Division
