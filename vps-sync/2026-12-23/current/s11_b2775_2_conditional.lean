import Mathlib

open Filter Topology CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.CE74.Stage2775

theorem projection {S V W R : Scheme} (f : S ⟶ V) [Surjective f]
    (g : W ⟶ V) (e : R ≅ pullback f g) :
    IsDominant (e.hom ≫ pullback.snd f g) := by
  infer_instance

noncomputable def ratio {A : Type*} (p : A → A) : ℝ :=
  (Nat.card {x : A // p x = x} : ℝ) / Nat.card A

theorem ratio_conj {A B : Type*} (e : A ≃ B) (p : A → A) (q : B → B)
    (comm : ∀ x, e (p x) = q (e x)) : ratio p = ratio q := by
  have hf : ∀ x, p x = x ↔ q (e x) = e x := by
    intro x
    rw [← comm x, e.injective.eq_iff]
  let fixed : {x : A // p x = x} ≃ {y : B // q y = y} :=
    { toFun := fun x => ⟨e x.val, (hf _).mp x.property⟩
      invFun := fun y => ⟨e.symm y.val, (hf _).mpr (by simpa using y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  unfold ratio
  rw [Nat.card_congr fixed, Nat.card_congr e]

theorem descent {G P Q : Type*} [Group G] [Group P] [Group Q]
    (T : ℕ → Subgroup G) (anti : Antitone T) (b : ℕ)
    (base : 0 < (T b).index)
    (π : P →* Q) (onto : Function.Surjective π) (nontrivial : Q → Prop)
    (A B : ℕ → Type*) [∀ j, Finite (A j)] [∀ j, Finite (B j)]
    (up : ∀ j, P → A j → A j) (down : ∀ j, Q → B j → B j)
    (sheets : ∀ j, b ≤ j → A j ≃ B j)
    (comm : ∀ j hj γ x, sheets j hj (up j γ x) = down j (π γ) (sheets j hj x))
    (fixed : ∀ γ, nontrivial (π γ) →
      Tendsto (fun j => ratio (up j γ)) atTop (𝓝 0))
    (degree : ∀ j, b ≤ j → Nat.card (A j) = ((T j).comap (T b).subtype).index)
    (volume : ℕ → ℝ) (cL : ℝ) (pos : 0 < cL)
    (tower_volume :
      (∀ γ : Q, ∀ a : ℕ, 0 < a → nontrivial (γ ^ a) →
        Tendsto (fun j => ratio (down j (γ ^ a))) atTop (𝓝 0)) →
      ∀ᶠ j in atTop, cL / 2 * Nat.card (B j) ≤ volume j) :
    (∀ γ, nontrivial γ → Tendsto (fun j => ratio (down j γ)) atTop (𝓝 0)) ∧
    0 < cL / (2 * ((T b).index : ℝ)) ∧
    ∀ᶠ j in atTop, cL / (2 * ((T b).index : ℝ)) * (T j).index ≤ volume j := by
  have transferred : ∀ γ, nontrivial γ →
      Tendsto (fun j => ratio (down j γ)) atTop (𝓝 0) := by
    intro γ hγ
    obtain ⟨δ, rfl⟩ := onto γ
    apply (fixed δ hγ).congr'
    filter_upwards [eventually_ge_atTop b] with j hj
    exact ratio_conj (sheets j hj) _ _ (comm j hj δ)
  have hb : (0 : ℝ) < (T b).index := by exact_mod_cast base
  refine ⟨transferred, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop b,
    tower_volume (fun γ a _ h => transferred (γ ^ a) h)] with j hj hv
  have idx : (T j).index = Nat.card (B j) * (T b).index := by
    rw [← Nat.card_congr (sheets j hj), degree j hj]
    exact (Subgroup.relIndex_mul_index (anti hj)).symm
  rw [idx, Nat.cast_mul]
  convert hv using 1
  field_simp

end Q473.CE74.Stage2775
