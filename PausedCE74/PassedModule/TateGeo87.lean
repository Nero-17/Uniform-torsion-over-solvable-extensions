import TateGeo74
import TateGeo79

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety

theorem geo87Primitive {L : Type*} [Field L] {p n : ℕ} (hp : p.Prime)
    (x : L) (upper : x ^ (p ^ (n+1)) = 1) (lower : x ^ (p ^ n) ≠ 1) :
    IsPrimitiveRoot x (p ^ (n+1)) := by
  have hd := orderOf_dvd_of_pow_eq_one upper
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hn : ¬ k ≤ n := by
    intro h
    apply lower
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [he]
    exact pow_dvd_pow p h
  have eq : orderOf x = p ^ (n+1) := by rw [he, show k = n+1 by omega]
  refine ⟨upper, ?_⟩
  intro j hj
  rw [← eq]
  exact orderOf_dvd_of_pow_eq_one hj

theorem geo87Chain {L : Type*} [Field L] [IsAlgClosed L]
    {p : ℕ} [Fact p.Prime] (z : L) (hz : z ^ p = 1) (hne : z ≠ 1) :
    ∃ ζ : ℕ → L, ζ 0 = z ∧ (∀ n, ζ (n+1) ^ p = ζ n) ∧
      (∀ n, ζ n ^ (p ^ n) = z) ∧ ∀ n, IsPrimitiveRoot (ζ n) (p ^ (n+1)) := by
  obtain ⟨ζ, h0, step, base, upper, lower⟩ := Q473Plus.compatibleRoots79 z hz hne
  exact ⟨ζ, h0, step, base, fun n => geo87Primitive Fact.out _ (upper n) (lower n)⟩

theorem geo87Card (K : Type) [Field K] [NumberField K]
    (p n : ℕ) [Fact p.Prime] :
    Nat.card (rootsOfUnity (p ^ n) (AlgebraicClosure K)) = p ^ n := by
  classical
  letI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p ^ n)
  simpa only [Nat.card_eq_fintype_card] using hζ.card_rootsOfUnity

theorem geo87Value {K E : Type} [Field K] [NumberField K]
    [Ring E] [StarRing E] {X : AbelianVariety K}
    {ident : E ≃+* ↥(geometricEndRing X)}
    (F : WeilFamily X ident)
    (e : F.W 1 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K))) :
    ∃ l : F.W 1 ≃+ ZMod 3, ∀ y z,
      (∀ x, l (F.pairing 1 x y) = l (F.pairing 1 x z)) → y = z := by
  apply geo74Weil
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (rootsOfUnity 3 (AlgebraicClosure K)) = 3
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa only [pow_one] using geo87Card K 3 1

end Q473Plus.Effect.RankTables

