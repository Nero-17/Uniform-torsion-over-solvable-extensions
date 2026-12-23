import Mathlib
import Q473.PrimeBridge.Lift

open scoped TensorProduct
open Q473.PrimeBridge
namespace Q473.CE74

variable (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T]

def tower1735 : AddSubgroup (ℕ → T) where
  carrier := {t | (∀ n, p ^ n • t n = 0) ∧
    ∀ m n : ℕ, m ≤ n → p ^ (n - m) • t n = t m}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun n => by simp [smul_add, hx.1 n, hy.1 n],
      fun m n h => by simp [smul_add, hx.2 m n h, hy.2 m n h]⟩
  neg_mem' := by
    intro x hx
    exact ⟨fun n => by simp [hx.1 n], fun m n h => by simp [hx.2 m n h]⟩

variable {p T} {J H : Type} [Fintype J] [AddCommGroup H]

noncomputable def red1735 (b : Module.Basis J ℤ H) (n : ℕ)
    (x : ℤ_[p] ⊗[ℤ] H) (i : J) : ZMod (p ^ n) :=
  PadicInt.toZModPow n ((b.baseChange ℤ_[p]).equivFun x i)

theorem period_tate_1735 (b : Module.Basis J ℤ H)
    (P : ∀ n : ℕ, (J → ZMod (p ^ n)) →+ T)
    (inj : ∀ n, Function.Injective (P n))
    (killed : ∀ n u, p ^ n • P n u = 0)
    (onto : ∀ n (t : T), p ^ n • t = 0 → ∃ u, P n u = t)
    (trans : ∀ m n : ℕ, ∀ h : m ≤ n, ∀ u,
      p ^ (n - m) • P n u =
        P m (fun i => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (u i))) :
    ∃ e : (ℤ_[p] ⊗[ℤ] H) ≃+ tower1735 p T,
      (∀ x n, (e x).val n = P n (red1735 b n x)) ∧
      (∀ (a : ℤ_[p]) x n, (e (a • x)).val n =
        (PadicInt.toZModPow n a).val • (e x).val n) ∧
      ∀ (f : Module.End ℤ_[p] (ℤ_[p] ⊗[ℤ] H)) (g : AddMonoid.End T),
        (∀ x n, P n (red1735 b n (f x)) = g (P n (red1735 b n x))) →
        ∀ x n, (e (f x)).val n = g ((e x).val n) := by
  classical
  let c := (b.baseChange ℤ_[p]).equivFun
  let F : (ℤ_[p] ⊗[ℤ] H) →+ tower1735 p T :=
    { toFun := fun x => ⟨fun n => P n (red1735 b n x), fun n => killed n _, by
        intro m n h
        rw [trans m n h]
        apply congrArg (P m)
        funext i
        exact PadicInt.cast_toZModPow m n h (c x i)⟩
      map_zero' := by
        apply Subtype.ext
        funext n
        change P n (red1735 b n 0) = 0
        have hz : red1735 (p := p) b n 0 = 0 := by
          funext i
          simp [red1735]
        rw [hz, map_zero]
      map_add' := by
        intro x y
        apply Subtype.ext
        funext n
        change P n (red1735 b n (x + y)) = P n (red1735 b n x) + P n (red1735 b n y)
        rw [← map_add]
        apply congrArg (P n)
        funext i
        simp [red1735] }
  have fi : Function.Injective F := by
    intro x y h
    apply c.injective
    funext i
    apply padic_ext_positive
    intro n _
    have he : P n (red1735 b n x) = P n (red1735 b n y) :=
      congrArg (fun t : tower1735 p T => t.val n) h
    exact congrFun (inj n he) i
  have fs : Function.Surjective F := by
    intro t
    choose u hu using fun n => onto n (t.val n) (t.property.1 n)
    have compat (m n : ℕ) (h : m ≤ n) :
        (fun i => ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (u n i)) = u m := by
      apply inj m
      rw [← trans m n h, hu, hu, t.property.2 m n h]
    have lift (i : J) : ∃ a : ℤ_[p], ∀ n : ℕ, 0 < n →
        PadicInt.toZModPow n a = u n i :=
      (existsUnique_padic_lift (p := p) (fun n _ => u n i)
        (fun m n _ h => congrFun (compat m n h) i)).exists
    choose a ha using lift
    refine ⟨c.symm a, Subtype.ext ?_⟩
    funext n
    change P n (red1735 b n (c.symm a)) = t.val n
    rw [← hu n]
    apply congrArg (P n)
    funext i
    change PadicInt.toZModPow n (c (c.symm a) i) = u n i
    rw [c.apply_symm_apply]
    by_cases hn : 0 < n
    · exact ha i n hn
    · haveI : Subsingleton (ZMod (p ^ n)) :=
        ZMod.subsingleton_iff.mpr (by rw [Nat.eq_zero_of_not_pos hn, pow_zero])
      exact Subsingleton.elim _ _
  refine ⟨AddEquiv.ofBijective F ⟨fi, fs⟩, fun _ _ => rfl, ?_, fun _ _ h => h⟩
  intro a x n
  letI : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  change P n (red1735 b n (a • x)) =
    (PadicInt.toZModPow n a).val • P n (red1735 b n x)
  rw [← map_nsmul]
  apply congrArg (P n)
  funext i
  simp [red1735, smul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]

end Q473.CE74
