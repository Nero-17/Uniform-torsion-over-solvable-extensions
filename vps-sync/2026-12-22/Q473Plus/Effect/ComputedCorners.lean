import Q473Plus.Effect.UniformDegree
import Q473.ModelBridge.Isogeny

namespace Q473Plus.Effect.ActionLists
open Isogeny
def multiplier (blocks : List Block) : ℕ :=
  ((tables blocks).map fun t => determinantBound t.maps).foldr max 1

theorem multiplier_pos (blocks : List Block) : 0 < multiplier blocks := by
  unfold multiplier
  generalize (List.map _ _) = l
  cases l with
  | nil => exact Nat.zero_lt_one
  | cons a l =>
    induction l generalizing a with
    | nil => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    | cons b l ih => exact lt_of_lt_of_le (ih b) (le_max_right _ _)
end Q473Plus.Effect.ActionLists

namespace Q473Plus.Effect.CornerTransport
open Isogeny
theorem geometric_degree_pair {R : Type*} [Ring R] 
    {e f : R} (he : e * e = e) (hf : f * f = f)
    {tables : List HomTable} {t : HomTable} (ht : t ∈ tables)
    (E : Coordinates e t.rank) (F : Coordinates f t.rank)
    (h : ∀ i k, t.maps k * E.action i = F.action i * t.maps k)
    (span : ∀ X : Matrix (Fin t.rank) (Fin t.rank) ℤ,
      (∀ i, X * E.action i = F.action i * X) →
        ∃ v, ∃ c : ℤ, c ≠ 0 ∧ linearCombination t.maps v = c • X)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e) :
    ∃ (a : ℕ) (x y : R), 0 < a ∧ a ≤ ((tables.map fun t => determinantBound t.maps).foldr max 1) ∧
      f * x * e = x ∧ e * y * f = y ∧ y * x = a • e ∧ x * y = a • f := by
  obtain ⟨v, hv⟩ := initial_witness E F t.maps span x₀ y₀ a₀ ha₀ hx₀ hyx₀
  obtain ⟨a, x, y, ha, hb, hx, hy, h₁, h₂⟩ := bounded_corner E F he hf t.maps h v hv
  exact ⟨a,x,y,ha,hb.trans (table_bound ht),hx,hy,h₁,h₂⟩

end Q473Plus.Effect.CornerTransport

namespace Q473Plus.Effect.CornerTransport
open Matrix Isogeny
variable {R : Type*} [Ring R] {e f : R} {r k : ℕ}
theorem computed_degree_pair 
    (he : e * e = e) (hf : f * f = f)
    {blocks : List ActionLists.Block} {block : ActionLists.Block} (hb : block ∈ blocks)
    (basisE : ideal e ≃+ (Fin block.rank → ℤ)) (basisF : ideal f ≃+ (Fin block.rank → ℤ))
    (b : Fin block.arity → R)
    (basis : ∀ z : R, ∃ v : Fin block.arity → ℤ, z = ∑ i, v i • b i)
    (hE : (coordinates basisE he).action ∘ b ∈ block.actions)
    (hF : (coordinates basisF hf).action ∘ b ∈ block.actions)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e) :
    ∃ (a : ℕ) (x y : R), 0 < a ∧ a ≤ ActionLists.multiplier blocks ∧
      f * x * e = x ∧ e * y * f = y ∧ y * x = a • e ∧ x * y = a • f := by
  let E := coordinates basisE he
  let F := coordinates basisF hf
  have ht := ActionLists.contains hb hE hF
  refine geometric_degree_pair he hf ht E F ?_ ?_ x₀ y₀ a₀ ha₀ hx₀ hyx₀
  · intro z p
    exact extend_action E F b basis _ (fun i =>
      HomGenerators.intertwines (E.action ∘ b) (F.action ∘ b) i p) z
  · intro X h
    exact HomGenerators.spans (E.action ∘ b) (F.action ∘ b) X (fun i => h (b i))

end Q473Plus.Effect.CornerTransport

namespace Q473Plus.Effect.ActionBlock
open Matrix BasisCertificate CornerTransport
variable {k r : ℕ}
theorem degree_pair {R : Type*} [Ring R] 
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (A : Finset (Fin k → Matrix (Fin r) (Fin r) ℤ))
    {blocks : List ActionLists.Block} (hb : block A ∈ blocks)
    (b : Fin k → R) (basis : ∀ z : R, ∃ v : Fin k → ℤ, z = ∑ i, v i • b i)
    (left : ∃ Y ∈ A, ∃ E : ideal e ≃+ (Fin r → ℤ),
      ∀ i x, E (rightMul e (b i) x) = Y i *ᵥ E x)
    (right : ∃ Y ∈ A, ∃ E : ideal f ≃+ (Fin r → ℤ),
      ∀ i x, E (rightMul f (b i) x) = Y i *ᵥ E x)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e) :
    ∃ (a : ℕ) (x y : R), 0 < a ∧ a ≤ ActionLists.multiplier blocks ∧
      f * x * e = x ∧ e * y * f = y ∧ y * x = a • e ∧ x * y = a • f := by
  obtain ⟨E, hE⟩ := member he b A left
  obtain ⟨F, hF⟩ := member hf b A right
  exact computed_degree_pair he hf hb E F b basis hE hF x₀ y₀ a₀ ha₀ hx₀ hyx₀

end Q473Plus.Effect.ActionBlock

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
universe u
variable {R : Type u} [Ring R] {k r : ℕ}
theorem degree_pair 
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (b : Fin k → R) (basis : ∀ z : R, ∃ v : Fin k → ℤ, z = ∑ i, v i • b i)
    (tr : Rᵐᵒᵖ →+ ℤ)
    (cyclic : ∀ x y, tr (x * y) = tr (y * x))
    (Δ : ℕ) [NeZero Δ] (hd : (TraceDual.gram (op ∘ b) tr).det.natAbs = Δ)
    (coeff : Fin k → Fin k → Fin k → ℤ)
    (mult : ∀ j i, b i * b j = ∑ k, coeff j k i • b k)
    (regular : ∀ j, tr (op (b j)) = ∑ i, coeff j i i)
    (C : ℕ) (hC : 1 ≤ C)
    (branch : ∀ (s : ℕ) (L : Type u) [AddCommGroup L] [Module Rᵐᵒᵖ L],
      Nonempty (L ≃+ (Fin s → ℤ)) →
      Nonempty (MinimaData (op ∘ b) C s L) ∨ Nonempty (SplitData Rᵐᵒᵖ s L))
    (left : Nonempty (ideal e ≃+ (Fin r → ℤ)))
    (right : Nonempty (ideal f ≃+ (Fin r → ℤ)))
    {maxRank : ℕ} (hr : r ≤ maxRank)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e) :
    ∃ (a : ℕ) (x y : R), 0 < a ∧ a ≤ ActionLists.multiplier (blocks k C Δ maxRank) ∧
      f * x * e = x ∧ e * y * f = y ∧ y * x = a • e ∧ x * y = a • f := by
  have expansion (z : Rᵐᵒᵖ) : ∃ v : Fin k → ℤ, z = ∑ i, v i • (op ∘ b) i := by
    obtain ⟨v, hv⟩ := basis z.unop
    refine ⟨v, unop_injective ?_⟩
    simpa [Function.comp_def, -zsmul_eq_mul] using hv
  have mulOp (j i : Fin k) : (op ∘ b) j * (op ∘ b) i =
      ∑ t, coeff j t i • (op ∘ b) t := by
    apply unop_injective
    simpa [Function.comp_def, -zsmul_eq_mul] using mult j i
  have both (d : R) (hd' : Nonempty (ideal d ≃+ (Fin r → ℤ))) :
      ∃ Y ∈ tables k C Δ r r, ∃ E : ideal d ≃+ (Fin r → ℤ),
        ∀ i x, E (rightMul d (b i) x) = Y i *ᵥ E x := by
    let _ := rightModule d
    exact cover (op ∘ b) tr expansion cyclic Δ hd coeff mulOp regular C hC branch
      r r le_rfl (ideal d) hd'
  exact ActionBlock.degree_pair he hf _ (block_mem k C Δ hr) b basis (both e left)
    (both f right) x₀ y₀ a₀ ha₀ hx₀ hyx₀

end Q473Plus.Effect.RankTables

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
universe u
variable {R : Type u} [Ring R] {k r : ℕ}
theorem regular_degree_pair 
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (D : Coordinates (1 : R) k)
    (Δ : ℕ) [NeZero Δ]
    (hd : (TraceDual.gram (op ∘ basisElement D) (oppositeTrace D)).det.natAbs = Δ)
    (C : ℕ) (hC : 1 ≤ C)
    (branch : ∀ (s : ℕ) (L : Type u) [AddCommGroup L] [Module Rᵐᵒᵖ L],
      Nonempty (L ≃+ (Fin s → ℤ)) →
      Nonempty (MinimaData (op ∘ basisElement D) C s L) ∨ Nonempty (SplitData Rᵐᵒᵖ s L))
    (left : Nonempty (ideal e ≃+ (Fin r → ℤ)))
    (right : Nonempty (ideal f ≃+ (Fin r → ℤ)))
    {maxRank : ℕ} (hr : r ≤ maxRank)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e) :
    ∃ (a : ℕ) (x y : R), 0 < a ∧ a ≤ ActionLists.multiplier (blocks k C Δ maxRank) ∧
      f * x * e = x ∧ e * y * f = y ∧ y * x = a • e ∧ x * y = a • f := by
  exact degree_pair he hf (basisElement D) (basis_expansion D) (oppositeTrace D)
    (oppositeTrace_cyclic D) Δ hd (regularCoefficients D) (regular_multiplication D)
    (regular_trace D) C hC branch left right hr x₀ y₀ a₀ ha₀ hx₀ hyx₀

end Q473Plus.Effect.RankTables

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
universe u
variable {R : Type u} [Ring R] {k r : ℕ}
theorem metric_degree_pair 
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (D : Coordinates (1 : R) k)
    (Δ : ℕ) [NeZero Δ]
    (hd : (TraceDual.gram (op ∘ basisElement D) (oppositeTrace D)).det.natAbs = Δ)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (left : Nonempty (ideal e ≃+ (Fin r → ℤ)))
    (right : Nonempty (ideal f ≃+ (Fin r → ℤ)))
    {maxRank : ℕ} (hr : r ≤ maxRank)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e) :
    ∃ (a : ℕ) (x y : R), 0 < a ∧ a ≤ ActionLists.multiplier (blocks k (tableBound (regularCoefficients D)) Δ maxRank) ∧
      f * x * e = x ∧ e * y * f = y ∧ y * x = a • e ∧ x * y = a • f := by
  refine regular_degree_pair he hf D Δ hd (tableBound (regularCoefficients D))
    (by unfold tableBound; omega) ?_ left right hr x₀ y₀ a₀ ha₀ hx₀ hyx₀
  intro s L _ _ hL
  obtain ⟨E⟩ := hL
  refine metric_branch (op ∘ basisElement D) ?_ (regularCoefficients D) ?_ (estimate s) E
  · intro z
    obtain ⟨v, hv⟩ := basis_expansion D z.unop
    refine ⟨v, unop_injective ?_⟩
    simpa [Function.comp_def, -zsmul_eq_mul] using hv
  · intro j i
    apply unop_injective
    simpa [Function.comp_def, -zsmul_eq_mul] using regular_multiplication D j i

end Q473Plus.Effect.RankTables

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
universe u
variable {R : Type u} [Ring R] {k r : ℕ}
theorem ideal_degree_pair 
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (D : Coordinates (1 : R) k)
    (Δ : ℕ) [NeZero Δ]
    (hd : (TraceDual.gram (op ∘ basisElement D) (oppositeTrace D)).det.natAbs = Δ)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e)
    (hy₀ : e * y₀ * f = y₀) (hxy₀ : x₀ * y₀ = a₀ • f) :
    ∃ (a : ℕ) (x y : R), 0 < a ∧ a ≤ ActionLists.multiplier (blocks k (tableBound (regularCoefficients D)) Δ k) ∧
      f * x * e = x ∧ e * y * f = y ∧ y * x = a • e ∧ x * y = a • f := by
  have fx : f * x₀ = x₀ := by
    calc
      f * x₀ = f * (f * x₀ * e) := congrArg (f * ·) hx₀.symm
      _ = x₀ := by rw [← mul_assoc,← mul_assoc,hf,hx₀]
  have ey : e * y₀ = y₀ := by
    calc
      e * y₀ = e * (e * y₀ * f) := congrArg (e * ·) hy₀.symm
      _ = y₀ := by rw [← mul_assoc,← mul_assoc,he,hy₀]
  have eq := le_antisymm (ideal_rank_le D x₀ y₀ a₀ ha₀ fx hyx₀)
    (ideal_rank_le D y₀ x₀ a₀ ha₀ ey hxy₀)
  obtain ⟨hr,left⟩ := ideal_basis_rank D e
  have right := (ideal_basis_rank D f).2
  rw [← eq] at right
  exact metric_degree_pair he hf D Δ hd estimate left right hr x₀ y₀ a₀ ha₀ hx₀ hyx₀
   

end Q473Plus.Effect.RankTables
