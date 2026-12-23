import s06_17550_multtrace
import s06_17550_conditional

namespace Q473.SplitDual17550
open Q473.MultTrace1755

variable {K B : Type*} [Field K] [CharZero K] [Fintype B] [DecidableEq B]
  (I M : B → Type*) [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
  [∀ b, Fintype (M b)] [∀ b, DecidableEq (M b)] [∀ b, Nonempty (M b)]

abbrev Block (K : Type*) := ∀ b, Matrix (I b) (I b) K
abbrev Pos := Σ b, I b × I b

def pairing (x y : Block I K) : K :=
  ∑ b, (repeatAction (M b) (x b) * repeatAction (M b) (y b)).trace

def rev (p : Pos I) : Pos I := ⟨p.1, p.2.2, p.2.1⟩

def coord (p : Pos I) : Block I K →ₗ[K] K where
  toFun x := x p.1 p.2.1 p.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def singleBlock (p : Pos I) : Block I K :=
  fun b => Matrix.of fun i j => if (⟨b, i, j⟩ : Pos I) = p then 1 else 0

theorem total (p : Pos I) (x : Block I K) :
    pairing I M x (singleBlock I (rev I p)) =
      (Fintype.card (M p.1) : K) * coord I p x := by
  rcases p with ⟨b,i,j⟩
  unfold pairing
  rw [Finset.sum_eq_single b]
  · have he : singleBlock I (K := K) (rev I ⟨b,i,j⟩) b =
        matrixUnit (K := K) j i := by
      ext u v
      by_cases hu : u = j <;> by_cases hv : v = i <;>
        simp [singleBlock, rev, matrixUnit, hu, hv, Sigma.mk.inj_iff]
    rw [he]
    exact Q473.MultTrace1755.trace_product (M b) (x b) i j
  · intro c _ hc
    have hz : repeatAction (M c) (singleBlock I (K := K) (rev I ⟨b,i,j⟩) c) = 0 := by
      ext u v
      have hn : (⟨c,u.1,v.1⟩ : Pos I) ≠ rev I ⟨b,i,j⟩ :=
        fun h => hc (congrArg Sigma.fst h)
      simp only [repeatAction, singleBlock, Matrix.of_apply, if_neg hn, zero_mul,
        Matrix.zero_apply]
    rw [hz, mul_zero, Matrix.trace_zero]
  · simp

theorem splitdual {ι : Type*} [Fintype ι] (e d : ι → Block I K)
    (dual : ∀ x, (∑ t, pairing I M (e t) x • d t) = x)
    (b c : B) (i j : I b) (u v : I c) :
    (∑ t, e t b i j * d t c u v) =
      if (⟨c,u,v⟩ : Pos I) = ⟨b,j,i⟩ then (Fintype.card (M b) : K)⁻¹ else 0 := by
  have hm : ∀ p : Pos I, (Fintype.card (M p.1) : K) ≠ 0 := by
    intro p
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Q473.S17550.s06_17550_conditional (coord I) (singleBlock I) (rev I)
    (fun p => (Fintype.card (M p.1) : K)) hm (pairing I M) _ (total I M)
    e d dual ⟨b,i,j⟩ ⟨c,u,v⟩
  rintro p ⟨a,k,l⟩
  rfl

end Q473.SplitDual17550
