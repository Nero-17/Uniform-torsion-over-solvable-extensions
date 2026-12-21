import FrameFree96
import FirstEntry91
import FiniteOrder91

namespace Q473Plus.Effect.RankTables
open Q473Plus.Lie.Grid.Model
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[3]

theorem frame_rigid97 {G T : Type*} [Group G] [Finite G]
    [AddCommGroup T] [Module (ZMod 3) T]
    (τ : G →* Mˣ) (faithful : Function.Injective τ)
    (ρ : G →* Equiv.Perm T)
    (compat : ∀ g, ρ g = 1 → ∃ B : M, (τ g).val = 1 + 3 * B)
    (f : (Fin d → ZMod 3) ≃ₗ[ZMod 3] T)
    (g : G) (fix : ∀ v, ρ g (f v) = f v) : g = 1 := by
  refine level_three_frame_free96 ρ ?_ f g fix
  intro a ha hρ
  apply faithful
  rw [map_one]
  apply Units.ext
  change (τ a).val = 1
  by_contra bad
  obtain ⟨n,hn,X,hX,i,j,hij⟩ := first_entry91 _ bad (compat a hρ)
  letI : Nonempty (Fin d) := ⟨i⟩
  have cancel : ∀ Z : M, (3:M) * Z = 0 → Z = 0 := by
    intro Z hz
    have scale : (3:M) * Z = (3:ℤ_[3]) • Z := by
      simpa only [Nat.cast_ofNat] using
        ((nsmul_eq_mul (3 : ℕ) Z).symm.trans
          (Nat.cast_smul_eq_nsmul ℤ_[3] (3 : ℕ) Z).symm)
    rw [scale] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hzero := finite_order_layer91 ((PadicInt.toZMod (p := 3)).mapMatrix
    (m := Fin d)) cancel τ a ha X n hn hX
  apply hij
  change ((3 : ℕ) : ℤ_[3]) ∣ X i j
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p (p := 3), ← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact congrArg (fun Y : Matrix (Fin d) (Fin d) (ZMod 3) => Y i j) hzero

#print axioms frame_rigid97
end Q473Plus.Effect.RankTables

