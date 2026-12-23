import s03_568_latticeclear
import s03_568_central
import s03_568_openpow

noncomputable section
namespace Q473.Sp568
open Matrix Filter Topology
abbrev I (n : ℕ) := Fin n ⊕ Fin n
variable {n : ℕ} {R : Type} [CommRing R]

abbrev form (n : ℕ) (R : Type) [CommRing R] := (J (Fin n) R).toBilin'

theorem alt : (form n R).IsAlt := by
  intro x
  rw [form, Matrix.toBilin'_apply', J, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib, mul_comm]

theorem nd : (form n R).Nondegenerate := by
  have right (y : I n → R) (h : ∀ x, form n R x y = 0) : y = 0 := by
    have hz (i : I n) : (J (Fin n) R *ᵥ y) i = 0 := by
      have e := h (Pi.single i 1)
      rw [form, Matrix.toBilin'_apply', single_dotProduct, one_mul] at e
      exact e
    funext i
    cases i with
    | inl i => simpa [J, fromBlocks_mulVec, neg_mulVec] using hz (.inr i)
    | inr i => simpa [J, fromBlocks_mulVec, neg_mulVec] using hz (.inl i)
  refine ⟨?_, right⟩
  intro x hx
  apply right x
  intro y
  rw [← (alt (n := n) (R := R)).neg_eq x y, hx, neg_zero]

def tr (w : I n → R) (t : R) : Matrix (I n) (I n) R :=
  1 + Matrix.of fun i j => (t * w i) * (J (Fin n) R *ᵥ w) j

theorem act (w : I n → R) (t : R) (x : I n → R) :
    tr w t *ᵥ x = x + (t * form n R x w) • w := by
  rw [tr, add_mulVec, one_mulVec, form, Matrix.toBilin'_apply']
  congr 1
  funext i
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem mem (w : I n → R) (t : R) : tr w t ∈ symplecticGroup (Fin n) R := by
  have keep (x y : I n → R) :
      form n R (tr w t *ᵥ x) (tr w t *ᵥ y) = form n R x y := by
    let B := form n R
    have ha : B.IsAlt := alt
    rw [act, act]
    change B (x + (t * B x w) • w) (y + (t * B y w) • w) = B x y
    rw [B.add_left, B.smul_left, B.add_right, B.add_right, B.smul_right,
      B.smul_right, ha.self_eq_zero, ← ha.neg_eq y w]
    ring
  apply SymplecticGroup.mem_iff'.mpr
  apply Matrix.ext
  intro i j
  have hp (x y : I n → R) :
      x ⬝ᵥ (((tr w t)ᵀ * J (Fin n) R * tr w t) *ᵥ y) =
        x ⬝ᵥ (J (Fin n) R *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simpa only [form, Matrix.toBilin'_apply'] using keep x y
  have e := hp (Pi.single i 1) (Pi.single j 1)
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul,
    mulVec_single_one, mulVec_single_one] at e
  exact e

def trans (w : I n → R) (t : R) : symplecticGroup (Fin n) R :=
  ⟨tr w t, mem w t⟩

theorem transport {S : Type} [CommRing S] (r : R →+* S)
    (w : I n → R) (t : R) (x : I n → S) :
    (trans w t).val.map r *ᵥ x =
      x + (r t * form n S x (r ∘ w)) • (r ∘ w) := by
  have eq : (trans w t).val.map r = tr (r ∘ w) (r t) := by
    change (tr w t).map r = _
    apply Matrix.ext
    intro i j
    cases j <;> simp [tr, Matrix.one_apply, J, fromBlocks_mulVec, neg_mulVec,
      Function.comp_def] <;> split_ifs <;> simp_all
  rw [eq, act]

variable {p : ℕ} [Fact p.Prime]

theorem enter (U : Subgroup (symplecticGroup (Fin n) ℤ_[p]))
    (hu : IsOpen (U : Set (symplecticGroup (Fin n) ℤ_[p]))) (w : I n → ℤ_[p]) :
    ∃ t : ℤ_[p], t ≠ 0 ∧ trans w t ∈ U := by
  have hc : Continuous (tr w) := by
    apply continuous_matrix
    intro i j
    simp only [tr, Matrix.add_apply, Matrix.of_apply]
    fun_prop
  have ht : Continuous (trans w) := hc.subtype_mk (mem w)
  have h0 : trans w 0 = 1 := by
    apply Subtype.ext
    change tr w 0 = 1
    apply Matrix.ext
    intro i j
    simp [tr]
  have lt : ‖(p : ℤ_[p])‖ < 1 := by
    change ‖((p : ℤ_[p]) : ℚ_[p])‖ < 1
    rw [PadicInt.coe_natCast]
    exact Padic.norm_p_lt_one
  have lim := (ht.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt)
  obtain ⟨k,hk⟩ := (lim.eventually (hu.mem_nhds (show trans w 0 ∈ U by
    rw [h0]; exact U.one_mem))).exists
  exact ⟨(p : ℤ_[p]) ^ k,pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),hk⟩

theorem scalar (U : Subgroup (symplecticGroup (Fin n) ℤ_[p]))
    (hu : IsOpen (U : Set (symplecticGroup (Fin n) ℤ_[p])))
    (F : Module.End ℚ_[p] (I n → ℚ_[p]))
    (comm : ∀ g ∈ U, Function.Commute F
      (g.val.map (algebraMap ℤ_[p] ℚ_[p])).mulVec) :
    ∃ c : ℚ_[p], ∀ x, F x = c • x := by
  let B := form n ℚ_[p]
  have all : ∀ v, Function.Commute F (fun x => x + B x v • v) := by
    apply LatticeClear568.commute_all B alt F
    intro w
    obtain ⟨t,ht,hm⟩ := enter U hu w
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [Function.iterate_one]
    let r := algebraMap ℤ_[p] ℚ_[p]
    have hn : r t ≠ 0 := fun h => ht (IsFractionRing.injective ℤ_[p] ℚ_[p]
      (h.trans (map_zero r).symm))
    intro x
    have e := comm _ hm x
    rw [transport, transport, map_add, mul_smul, mul_smul, map_smul] at e
    have h := congrArg (fun y : I n → ℚ_[p] => (r t)⁻¹ • y) (add_left_cancel e)
    change (r t)⁻¹ • (r t • F (B x (r ∘ w) • (r ∘ w))) =
      (r t)⁻¹ • (r t • (B (F x) (r ∘ w) • (r ∘ w))) at h
    rw [inv_smul_smul₀ hn, inv_smul_smul₀ hn] at h
    change F (x + B x (r ∘ w) • (r ∘ w)) = F x + B (F x) (r ∘ w) • (r ∘ w)
    rw [map_add, h]
  apply CE74.Central568.central B alt nd F
  intro v
  exact ⟨1,Nat.one_pos,by simpa only [Function.iterate_one] using all v⟩

end Q473.Sp568
