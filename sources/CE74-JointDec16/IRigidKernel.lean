import ITateProd
import IRigidTate

namespace Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {R : Type*} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {p : ℕ}

theorem level_shift (x : tower R p M) (k n : ℕ) :
    (p ^ n : ℕ) • x.val (k + n) = x.val k := by
  induction n with
  | zero => rw [pow_zero, one_smul, Nat.add_zero]
  | succ n ih =>
    rw [pow_succ, mul_smul, ← Nat.add_assoc, x.property.2 (k+n), ih]

def levelProjection (R : Type*) [CommRing R] [Module R M] (p n : ℕ) :
    tower R p M →+ ↥(division M (p ^ n)) where
  toFun x := ⟨x.val n, by
    change (p ^ n : ℕ) • x.val n = 0
    simpa only [Nat.zero_add] using (level_shift x 0 n).trans x.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem level_kernel (x : tower R p M) (n : ℕ) :
    x ∈ (levelProjection R p n).ker ↔ ∃ y : tower R p M, (p ^ n : ℕ) • y = x := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    have hz : x.val n = 0 := congrArg Subtype.val h
    let y : tower R p M := ⟨fun k => x.val (n + k),
      by exact ⟨by simpa only [Nat.add_zero] using hz, fun k => x.property.2 (n+k)⟩⟩
    refine ⟨y, Subtype.ext ?_⟩
    funext k
    change (p ^ n : ℕ) • x.val (n+k) = x.val k
    rw [Nat.add_comm, level_shift]
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    change (p ^ n : ℕ) • y.val n = 0
    simpa only [Nat.zero_add] using (level_shift y 0 n).trans y.property.1

theorem level_compatible (x : tower R p M) (n : ℕ) :
    p • (levelProjection R p (n+1) x).val = (levelProjection R p n x).val :=
  x.property.2 n

end Q473.ITateProd
