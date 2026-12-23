import Mathlib

namespace Q473.CE74.Search1064

variable {T : Type}

def accepted (root check : T → Bool) (decode : List Bool → Option T)
    (bits : List Bool) : Option T := do
  let t ← decode bits
  if root t && check t then some t else none

noncomputable def layer (n : ℕ) : List (List Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).toList.map List.ofFn

noncomputable def search (root check : T → Bool) (decode : List Bool → Option T)
    (fuel : ℕ) : Option T :=
  (((List.range fuel).flatMap layer).filterMap (accepted root check decode)).head?

theorem sound {root check : T → Bool} {decode : List Bool → Option T}
    {fuel : ℕ} {t : T} (h : search root check decode fuel = some t) :
    (∃ b, decode b = some t) ∧ root t = true ∧ check t = true := by
  unfold search at h
  have hm : t ∈ (((List.range fuel).flatMap layer).filterMap (accepted root check decode)) := by
    cases he : (((List.range fuel).flatMap layer).filterMap (accepted root check decode)) with
    | nil => rw [he] at h; contradiction
    | cons u us =>
      rw [he] at h
      have hu : u = t := Option.some.inj h
      simp [hu]
  obtain ⟨b, _, hb⟩ := List.mem_filterMap.mp hm
  cases he : decode b with
  | none => simp [accepted, he] at hb
  | some u =>
    simp [accepted, he] at hb
    obtain ⟨hgood, rfl⟩ := hb
    exact ⟨⟨b, he⟩, hgood⟩

theorem complete (root check : T → Bool) (decode : List Bool → Option T)
    (encodable : ∀ t, ∃ b, decode b = some t)
    (existsGood : ∃ t, root t = true ∧ check t = true) :
    ∃ fuel t, search root check decode fuel = some t ∧
      root t = true ∧ check t = true := by
  obtain ⟨t, hr, hc⟩ := existsGood
  obtain ⟨b, hb⟩ := encodable t
  have hl : b ∈ layer b.length := by
    apply List.mem_map.mpr
    exact ⟨b.get, by simp, List.ofFn_get b⟩
  have hm : t ∈ (((List.range (b.length + 1)).flatMap layer).filterMap
      (accepted root check decode)) := by
    exact List.mem_filterMap.mpr ⟨b, List.mem_flatMap.mpr
      ⟨b.length, List.mem_range.mpr (Nat.lt_succ_self _), hl⟩, by simp [accepted, hb, hr, hc]⟩
  cases he : (((List.range (b.length + 1)).flatMap layer).filterMap
      (accepted root check decode)) with
  | nil => rw [he] at hm; simp at hm
  | cons u us =>
    have hs : search root check decode (b.length + 1) = some u := by
      unfold search
      rw [he]
      rfl
    exact ⟨_, u, hs, (sound hs).2⟩

end Q473.CE74.Search1064