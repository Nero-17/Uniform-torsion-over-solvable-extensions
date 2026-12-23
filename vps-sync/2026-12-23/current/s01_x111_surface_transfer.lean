import s03_731_fixed_tower
import s01_x111_actual_period_join

namespace Q473Plus.Surface.Transfer111
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact FixedTower731 Q473.CE74.ActualPeriod111

set_option maxHeartbeats 1200000

private theorem sylow_count (G : Type*) [CommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] :
    Nat.card {x : G // ∃ k : ℕ, x ^ (p ^ k) = 1} =
      p ^ padicValNat p (Nat.card G) := by
  let P : Sylow p G := Classical.arbitrary _
  have hp : p.Prime := Fact.out
  have eq : {x : G | ∃ k : ℕ, x ^ (p ^ k) = 1} = (P.1 : Set G) := by
    ext x
    constructor
    · rintro ⟨k, hk⟩
      have co : P.1.index.Coprime (orderOf x) :=
        ((hp.coprime_iff_not_dvd.mpr P.not_dvd_index).symm.pow_right k).of_dvd_right
          (orderOf_dvd_of_pow_eq_one hk)
      obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime co
      have hx := P.1.pow_mem (P.1.pow_index_mem x) j
      exact hj ▸ hx
    · intro hx
      refine ⟨(Nat.card G).factorization p, ?_⟩
      rw [← P.card_eq_multiplicity]
      exact congrArg (fun t : P => (t : G)) (pow_card_eq_one' (x := (⟨x,hx⟩ : P)))
  have h := (congrArg (fun S : Set G => Nat.card S) eq).trans P.card_eq_multiplicity
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact h

variable {K : Type} [Field K] [NumberField K]

theorem layer_count (A : AbelianVariety K) (p h : ℕ) [Fact p.Prime]
    [Finite (torsionOver A (solvableLayer K h))] :
    Nat.card (PrimaryTower A p h) =
      p ^ padicValNat p (Nat.card (torsionOver A (solvableLayer K h))) := by
  let X := ↥(layers A h)
  letI : Finite X := Finite.of_injective (layerEquiv A h) (layerEquiv A h).injective
  let e : ↥(PrimaryTower A p h) ≃ {x : X // ∃ k : ℕ, (p^k) • x = 0} :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, by
        obtain ⟨k,hk⟩ := x.val.property
        exact ⟨k, Subtype.ext hk⟩⟩
      invFun := fun y => ⟨⟨y.val.val, by
        obtain ⟨k,hk⟩ := y.property
        exact ⟨k, congrArg (fun t : X => t.val) hk⟩⟩, y.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, ← Nat.card_congr (layerEquiv A h).toEquiv]
  exact sylow_count (Multiplicative X) p

private theorem repeat_shift (f : ℕ → ℚ) (b s : ℕ)
    (hs : ∀ h ≥ b, f (h+s) = f h) (h : ℕ) (hh : b ≤ h) (k : ℕ) :
    f (h + k*s) = f h := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hs _ (by omega), ih]

private theorem slope (u : ℕ → ℚ) (a b : ℚ) (s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    (ha : Shift (fun h => u h - a * 2^h) s)
    (hb : Shift (fun h => u h - b * 2^h) t) : a = b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  let h := max i j
  have h₁ := repeat_shift (fun z => u z - a * 2^z) i s hi h (le_max_left _ _) t
  have h₂ := repeat_shift (fun z => u z - b * 2^z) j t hj h (le_max_right _ _) s
  change u (h+t*s) - a * 2^(h+t*s) = u h - a * 2^h at h₁
  change u (h+s*t) - b * 2^(h+s*t) = u h - b * 2^h at h₂
  rw [Nat.mul_comm s t] at h₂
  have lt : (2:ℚ)^h < 2^(h + t*s) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.lt_add_of_pos_right (Nat.mul_pos ht hs))
  have eq : (a-b) * ((2:ℚ)^(h+t*s) - 2^h) = 0 := by
    linear_combination h₂ - h₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr lt.ne'))

noncomputable def mass (A : AbelianVariety K) (h : ℕ) :=
  Nat.card (torsionOver A (solvableLayer K h))

theorem surface_transfer {A : AbelianVariety K} (F : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K F] [NumberField ↥F] (B : PullbackModel A (baseSpecMap F))
    {p r L : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hL : 2 ≤ L) (hr : 7*L ≤ 4*r)
    (hc : ∀ h : ℕ, 0 < h → Nat.card (PrimaryTower B.variety p h) =
      p^(4*r*2^h-7*L+1+correction p L h))
    (fin : ∀ h, Finite (torsionOver B.variety (solvableLayer ↥F h)))
    (q N : ℕ → ℕ) (a : ℕ → ℚ) (S : Finset ℕ) (mem : p ∈ S)
    (prime : ∀ l ∈ S, Nat.Prime l)
    (cover : ∀ h, (mass B.variety h).primeFactors ⊆ S)
    (period : ∀ l ∈ S, 0 < q l)
    (step : ∀ l ∈ S, ∀ h : ℕ, N l ≤ h →
      (padicValNat l (mass B.variety (h + q l)) : ℚ) - padicValNat l (mass B.variety h) =
      ((2 : ℚ) ^ q l - 1) * a l * 2 ^ h) :
    (∀ h, Nat.card (PrimaryTower B.variety p h) =
      p ^ padicValNat p (mass B.variety h)) ∧
    a p = 4 * (r : ℚ) ∧
    IsLeast {s : ℕ | 0 < s ∧ Shift (E (mass B.variety) a p) s}
      (orderOf (2 : ZMod (p^(L-1)))) ∧
    ∀ d, Shift (T (mass B.variety) a S) d →
      orderOf (2 : ZMod (p^(L-1))) ∣ d ∧ (p = 5 → 4 * 5^(L-2) ∣ d) := by
  letI : ∀ h, Finite (torsionOver B.variety (solvableLayer ↥F h)) := fin
  let M := mass B.variety
  let count := fun h => Nat.card (PrimaryTower B.variety p h)
  let n := orderOf (2 : ZMod (p^(L-1)))
  let u := fun h => (padicValNat p (M h) : ℚ)
  have card (h : ℕ) : count h = p ^ padicValNat p (M h) :=
    layer_count B.variety p h
  have logeq (h : ℕ) : Nat.log p (count h) = padicValNat p (M h) := by
    rw [card, Nat.log_pow (show 1 < p by omega)]
  have bridge (s : ℕ) : periodOfError p r s count ↔
      Shift (fun h => u h - 4 * (r : ℚ) * 2^h) s := by
    unfold periodOfError Shift
    apply exists_congr
    intro b
    apply forall_congr'
    intro h
    apply forall_congr'
    intro _
    change ((Nat.log p (count (h+s)) : ℤ) - (4:ℤ)*r*2^(h+s) = (Nat.log p (count h) : ℤ) - (4:ℤ)*r*2^h) ↔ ((padicValNat p (M (h+s)) : ℚ) - 4*(r:ℚ)*2^(h+s) = (padicValNat p (M h) : ℚ) - 4*(r:ℚ)*2^h)
    rw [logeq, logeq]
    constructor
    · intro he
      exact_mod_cast he
    · intro he
      exact_mod_cast he
  have pos : ∀ h, 0 < M h := by
    intro h
    change 0 < Nat.card (torsionOver B.variety (solvableLayer ↥F h))
    exact Nat.card_pos
  obtain ⟨_, _, m, _, _, least, transfer⟩ :=
    actual_period_join M q N a S pos prime cover period step
  obtain ⟨normal, five⟩ := fixed_tower F B hp hL hr hc
  let i : ↥S := ⟨p,mem⟩
  have lm : IsLeast {s : ℕ | 0 < s ∧ Shift (E M a p) s} (m i) := least i
  have cal : a p = 4 * (r : ℚ) :=
    slope u (a p) (4 * (r : ℚ)) (m i) n lm.1.1 normal.2.1.1
      lm.1.2 ((bridge n).mp normal.2.1.2)
  have unify (k : ℕ) (hk : leastPeriods p r count k) : m i = k := by
    apply lm.unique
    have he : {s : ℕ | 0 < s ∧ Shift (E M a p) s} =
        {s : ℕ | 0 < s ∧ periodOfError p r s count} := by
      ext s
      have ec : E M a p = fun h => u h - 4 * (r : ℚ) * 2^h := by
        funext h
        simp only [E, cal, u]
      change (0 < s ∧ Shift (E M a p) s) ↔ (0 < s ∧ periodOfError p r s count)
      rw [bridge s, ec]
    rw [he]
    exact hk.2
  have eq : m i = n := unify n normal
  have ln := lm
  rw [eq] at ln
  refine ⟨card, cal, ln, ?_⟩
  intro d hd
  have dvd := (transfer d hd i).2
  constructor
  · rw [eq] at dvd
    exact dvd
  · intro h5
    rw [unify _ (five h5)] at dvd
    exact dvd

end Q473Plus.Surface.Transfer111
