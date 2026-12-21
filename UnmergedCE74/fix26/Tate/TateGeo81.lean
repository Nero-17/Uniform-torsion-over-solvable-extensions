import Mathlib

namespace Q473Plus
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {G H : Type*} [CommGroup G] [CommGroup H]

theorem root_bijective81 [Finite G] (ζ : G)
    (ord : orderOf ζ = N) (card : Nat.card G = N) :
    Function.Bijective (fun a : ZMod N => ζ ^ a.val) := by
  classical
  letI := Fintype.ofFinite G
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by rw [ZMod.card, ← Nat.card_eq_fintype_card, card]⟩
  intro a b hab
  have aux (i j : ℕ) (hj : j < N) (hij : i ≤ j)
      (he : ζ ^ i = ζ ^ j) : i = j := by
    have hp : ζ ^ (j - i) = 1 := by
      apply mul_left_cancel (a := ζ ^ i)
      rw [← pow_add, Nat.add_sub_of_le hij, mul_one, he]
    have hd := orderOf_dvd_of_pow_eq_one hp
    rw [ord] at hd
    by_contra hn
    have := Nat.le_of_dvd (show 0 < j - i by omega) hd
    omega
  apply ZMod.val_injective
  rcases le_total a.val b.val with h | h
  · exact aux _ _ b.val_lt h hab
  · exact (aux _ _ a.val_lt h hab.symm).symm

theorem root_unique81 [Finite G] (ζ : G)
    (ord : orderOf ζ = N) (card : Nat.card G = N) (u : G) :
    ∃! a : ZMod N, ζ ^ a.val = u := by
  obtain ⟨a, ha⟩ := (root_bijective81 ζ ord card).2 u
  exact ⟨a, ha, fun b hb => (root_bijective81 ζ ord card).1 (hb.trans ha.symm)⟩

noncomputable def root_ident81 [Finite G] (ζ : G)
    (ord : orderOf ζ = N) (card : Nat.card G = N) :
    ZMod N ≃+ Additive G where
  toEquiv := Equiv.ofBijective (fun a : ZMod N => Additive.ofMul (ζ ^ a.val))
    (root_bijective81 ζ ord card)
  map_add' x y := by
    change Additive.ofMul (ζ ^ (x+y).val) = Additive.ofMul (ζ ^ x.val * ζ ^ y.val)
    apply congrArg Additive.ofMul
    have period : ζ ^ N = 1 := ord ▸ pow_orderOf_eq_one ζ
    rw [ZMod.val_add, ← pow_add]
    conv =>
      rhs
      rw [← Nat.mod_add_div (x.val + y.val) N, pow_add, pow_mul, period, one_pow, mul_one]

theorem root_map81 (e : ZMod N ≃+ Additive G) (e' : ZMod M ≃+ Additive H)
    (T : Additive G →+ Additive H) (f : ZMod N →+ ZMod M)
    (h : T (e 1) = e' (f 1)) (u : Additive G) :
    e'.symm (T u) = f (e.symm u) := by
  obtain ⟨x, rfl⟩ := e.surjective u
  rw [e.symm_apply_apply]
  have hx : x.val • (1 : ZMod N) = x := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  calc
    e'.symm (T (e x)) = e'.symm (T (e (x.val • (1 : ZMod N)))) := by rw [hx]
    _ = f x := by
      rw [map_nsmul, map_nsmul, h, map_nsmul, e'.symm_apply_apply, ← map_nsmul, hx]

theorem root_equiv81 (e : ZMod N ≃+ Additive G) (σ : Additive G →+ Additive G)
    (c : ZMod N) (h : σ (e 1) = e c) (u : Additive G) :
    e.symm (σ u) = c * e.symm u := by
  let f : ZMod N →+ ZMod N :=
    { toFun := fun a => c * a
      map_zero' := mul_zero c
      map_add' := fun a b => mul_add c a b }
  exact root_map81 e e σ f (by change σ (e 1) = e (c * 1); rw [mul_one, h]) u

theorem root_transition81 (d : M ∣ N)
    (e : ZMod N ≃+ Additive G) (e' : ZMod M ≃+ Additive H)
    (T : Additive G →+ Additive H) (h : T (e 1) = e' 1) (u : Additive G) :
    e'.symm (T u) = ZMod.castHom d (ZMod M) (e.symm u) := by
  exact root_map81 e e' T (ZMod.castHom d (ZMod M)).toAddMonoidHom
    (h.trans (congrArg e' (map_one (ZMod.castHom d (ZMod M))).symm)) u

end Q473Plus
