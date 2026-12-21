import TateGeo81
import TateGeo86

namespace Q473Plus.Cad.LevelThree
variable {L : Type} [Field L]

def downHom86 (F : Type) [Field F] (p n : ℕ) :
    ↥(rootsOfUnity (p ^ (n + 1)) F) →* ↥(rootsOfUnity (p ^ n) F) where
  toFun := down86 F p n
  map_one' := Subtype.ext (one_pow p)
  map_mul' x y := Subtype.ext (mul_pow x.val y.val p)

theorem downHom86_ker (p n : ℕ) (x : ↥(rootsOfUnity (p ^ (n + 1)) L)) :
    x ∈ (downHom86 L p n).ker ↔ x.val ∈ rootsOfUnity p L := by
  change down86 L p n x = 1 ↔ x.val ^ p = 1
  exact ⟨fun h => congrArg (fun z : ↥(rootsOfUnity (p ^ n) L) => z.val) h,
    fun h => Subtype.ext h⟩

def geo89Incl (L : Type) [Field L] (n : ℕ) :
    Additive (rootsOfUnity n L) →+ Additive Lˣ where
  toFun z := Additive.ofMul z.toMul.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem geo89Incl_injective (n : ℕ) : Function.Injective (geo89Incl L n) := by
  intro a b h
  exact congrArg Additive.ofMul (show a.toMul = b.toMul from
    Subtype.ext (congrArg Additive.toMul h))

def rootDown91 (p n : ℕ) : Additive (rootsOfUnity (p^(n+1)) L) →+
    Additive (rootsOfUnity (p^n) L) where
  toFun z := Additive.ofMul (downHom86 L p n z.toMul)
  map_zero' := congrArg Additive.ofMul (map_one (downHom86 L p n))
  map_add' x y := congrArg Additive.ofMul (map_mul (downHom86 L p n) x.toMul y.toMul)

theorem rootCoordinates91 (p n : ℕ) [Fact p.Prime]
    (high : ZMod (p^(n+1)) ≃+ Additive (rootsOfUnity (p^(n+1)) L))
    (low : ZMod (p^n) ≃+ Additive (rootsOfUnity (p^n) L))
    (step : rootDown91 p n (high 1) = low 1)
    (x : Additive (rootsOfUnity (p^(n+1)) L)) :
    low.symm (rootDown91 p n x) =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n)) (high.symm x) :=
  Q473Plus.root_transition81 _ high low (rootDown91 p n) step x

variable {U V U' V' C : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup C]
theorem geo89Both (p : ℕ) (high : U →+ V →+ C) (low : U' →+ V' →+ C)
    (downA : U → U') (downB : V → V') (inclB : V' → V)
    (slot : ∀ x z, high x (inclB z) = low (downA x) z)
    (link : ∀ y, inclB (downB y) = p • y) (x : U) (y : V) :
    p • high x y = low (downA x) (downB y) := by
  rw [← map_nsmul, ← link y, slot]

noncomputable def geo87Restrict (p n : ℕ) (kill : ∀ x : U, (p ^ n : ℕ) • x = 0)
    (E : V → U →+ Additive Lˣ) (x : U) (y : V) : ↥(rootsOfUnity (p ^ n) L) := by
  refine ⟨(E y x).toMul, ?_⟩
  change (E y x).toMul ^ (p ^ n) = 1
  have h := map_nsmul (E y) (p ^ n) x
  rw [kill x, map_zero] at h
  exact congrArg Additive.toMul h.symm

end Q473Plus.Cad.LevelThree
