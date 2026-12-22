import Q473Plus.Effect.CoverPadded
namespace Q473Plus.Effect
variable {α β : Type*}

def Strata.reindex (f : α → β) : Strata α → Strata β
  | .finite d => .finite d
  | .recurse b => .recurse (f b)
  | .add p q => .add (p.reindex f) (q.reindex f)
  | .cover d p => .cover d (p.reindex f)
  | .power n b g => .power n (f b) (f ∘ g)

theorem Represents.reindex {occ : α → ℕ → Prop} {p : Strata α} {k : ℕ}
    (h : Represents occ p k) (f : α → β) (dest : β → ℕ → Prop)
    (lift : ∀ b j, occ b j → dest (f b) j) : Represents dest (p.reindex f) k := by
  induction h with
  | finite h => exact .finite h
  | recurse h => exact .recurse (lift _ _ h)
  | add _ _ h l r => exact .add l r h
  | cover parts _ h hp => exact .cover parts hp h
  | power s op base fibres top =>
    refine .power s op (fun h => lift _ _ (base h)) ?_ top
    intro xs hx ho
    obtain ⟨bad,hb,sub⟩ := fibres xs hx ho
    exact ⟨bad,lift _ _ hb,sub⟩

namespace Payload.GeometricFamily.Ranked
variable {K : Type} [Field K] {P : Ranked K → Prop} {a b : Subtype P}

def widen (h : b.val.r ≤ a.val.r) (d : b.val.r = a.val.r → b.val.d ≤ a.val.d)
    (x : Smaller (measure P) b) : Smaller (measure P) a := by
  refine ⟨x.val,?_⟩
  have drop := x.property
  change Prod.Lex (· < ·) (· < ·) (x.val.val.r,x.val.val.d) (b.val.r,b.val.d) at drop
  change Prod.Lex (· < ·) (· < ·) (x.val.val.r,x.val.val.d) (a.val.r,a.val.d)
  rw [Prod.lex_def] at drop ⊢
  simp only at drop ⊢
  omega

def handles (a : Subtype P) (F : GeometricFamily K) (p : Strata (Smaller (measure P) a)) :=
  ∀ k, F.occurs k → Represents (fun c => fun j => j = 0 ∨ c.val.val.family.occurs j) p k

theorem handles.move {p : Strata (Smaller (measure P) b)}
    (valid : handles b b.val.family p) (h : b.val.r ≤ a.val.r)
    (d : b.val.r = a.val.r → b.val.d ≤ a.val.d) :
    handles a b.val.family (p.reindex (widen h d)) :=
  fun k hk => (valid k hk).reindex _ _ (fun _ _ hj => hj)

theorem handles.padded {F : GeometricFamily K} {p : Strata (Smaller (measure P) a)}
    (valid : handles a F p) {k : ℕ} (hk : k = 0 ∨ F.occurs k) :
    Represents (fun c => fun j => j = 0 ∨ c.val.val.family.occurs j) p k := by
  rcases hk with rfl | occ
  · exact p.represents_zero (fun _ => Or.inl rfl)
  exact valid k occ

theorem handles.combine {F G H : GeometricFamily K} {p q : Strata (Smaller (measure P) a)}
    (left : handles a G p) (right : handles a H q)
    (cover : ∀ k, F.occurs k → ∃ i j, (i = 0 ∨ G.occurs i) ∧
      (j = 0 ∨ H.occurs j) ∧ k ≤ i + j) : handles a F (.add p q) := by
  intro k hk
  obtain ⟨i,j,hi,hj,le⟩ := cover k hk
  exact .add (left.padded hi) (right.padded hj) le
end Payload.GeometricFamily.Ranked
end Q473Plus.Effect
