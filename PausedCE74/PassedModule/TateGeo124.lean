import TateGeo104

namespace Q473Plus.Cad.LevelThree
open Q473Plus.Effect.RankTables

theorem rootOrder104 {L : Type} [Field L] {N : ℕ} (u : ↥(rootsOfUnity N L))
    (h : IsPrimitiveRoot (u.val : L) N) : orderOf u = N := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    change u.val ^ N = 1
    exact u.property
  · apply h.dvd_of_pow_eq_one
    have e := congrArg (fun w : ↥(rootsOfUnity N L) => w.val) (pow_orderOf_eq_one u)
    change u.val ^ orderOf u = 1 at e
    have hc := congrArg (fun a : Lˣ => (a : L)) e
    rw [unitPow104] at hc
    exact hc

theorem rootOne104 {N : ℕ} [NeZero N] {G : Type*} [CommGroup G] [Finite G]
    (u : G) (ord : orderOf u = N) (card : Nat.card G = N) :
    Q473Plus.root_ident81 u ord card 1 = Additive.ofMul u := by
  change Additive.ofMul (u ^ (1 : ZMod N).val) = Additive.ofMul u
  apply congrArg Additive.ofMul
  have hv : (1 : ZMod N).val = 1 % N := by
    rw [← Nat.cast_one (R := ZMod N), ZMod.val_natCast]
  have hu : u ^ N = 1 := by rw [← ord, pow_orderOf_eq_one]
  rw [hv]
  calc
    u ^ (1 % N) = u ^ (1 % N + N * (1 / N)) := by
      rw [pow_add, pow_mul, hu, one_pow, mul_one]
    _ = u := by rw [Nat.mod_add_div, pow_one]

theorem compatibleCoordinates124 (K : Type) [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (z : AlgebraicClosure K) (hz : z ^ p = 1) (hne : z ≠ 1) :
    ∃ e : (n : ℕ) → ZMod (p^(n+1)) ≃+ Additive (rootsOfUnity (p^(n+1)) (AlgebraicClosure K)),
      (((e 0 1).toMul.val : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) = z ∧
      ∀ n x, (e n).symm (rootDown91 p (n+1) x) =
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n+1))) (ZMod (p^(n+1))) ((e (n+1)).symm x) := by
  classical
  obtain ⟨u, h0, prim, step⟩ := compatibleGenerators104 z hz hne
  let e := fun n : ℕ => Q473Plus.root_ident81 (u n) (rootOrder104 _ (prim n)) (geo87Card K p (n+1))
  have gen (n : ℕ) : e n 1 = Additive.ofMul (u n) := rootOne104 _ _ _
  refine ⟨e, ?_, ?_⟩
  · rw [gen]
    exact h0
  · intro n x
    apply rootCoordinates91 p (n+1) (e (n+1)) (e n) _ x
    rw [gen, gen]
    exact step n

end Q473Plus.Cad.LevelThree

