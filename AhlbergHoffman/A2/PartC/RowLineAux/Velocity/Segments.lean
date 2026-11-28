/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartC.StripAuxMetric
public import AhlbergHoffman.R418.Basic.Geodesic

/-! # Finite segments of a single bigeodesic -/

@[expose] public section

open Set SimpleGraph

namespace AhlbergHoffman.A2.PartC.RowVelocity

theorem geodesic_copy {ω : Config} {u v u' v' : ℤ × ℤ} {p : grid.Walk u v}
    (hu : u = u') (hv : v = v') (hp : IsGeodesic ω p) :
    IsGeodesic ω (p.copy hu hv) := by
  cases hu
  cases hv
  exact hp

theorem getVert_raySegment (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (a n k : ℕ) (hk : k ≤ n) : (raySegment g hg a n).getVert k = g (a + k) := by
  rw [Walk.getVert_eq_support_getElem _ (by rw [Glue.length_raySegment]; exact hk)]
  simp only [Glue.support_raySegment, List.getElem_map, List.getElem_range]

theorem line_adj {ω : Config} {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ) (i : ℤ) :
    grid.Adj (ℓ i) (ℓ (i + 1)) := by
  simpa only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add] using (hℓ i).choose 0

/-- The geodesic segment with prescribed integer endpoints in increasing order. -/
def segment {ω : Config} {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ)
    (a b : ℤ) (hab : a ≤ b) : grid.Walk (ℓ a) (ℓ b) :=
  (Glue.rayPrefix (fun k : ℕ => ℓ (a + k)) (hℓ a).choose (b - a).toNat).copy
    (by simp only [Nat.cast_zero, add_zero])
    (by rw [Int.toNat_of_nonneg (sub_nonneg.2 hab), add_sub_cancel])

theorem segment_length {ω : Config} {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ)
    (a b : ℤ) (hab : a ≤ b) : (segment hℓ a b hab).length = (b - a).toNat := by
  simp only [segment, Walk.length_copy, Glue.length_rayPrefix]

theorem segment_isGeodesic {ω : Config} {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ)
    (a b : ℤ) (hab : a ≤ b) : IsGeodesic ω (segment hℓ a b hab) := by
  exact geodesic_copy _ _ (Glue.isGeodesic_rayPrefix (hℓ a).choose
    (hℓ a).choose_spec (b - a).toNat)

theorem segment_getVert {ω : Config} {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ)
    (a b : ℤ) (hab : a ≤ b) {k : ℕ} (hk : (k : ℤ) ≤ b - a) :
    (segment hℓ a b hab).getVert k = ℓ (a + k) := by
  simp only [segment, Walk.getVert_copy]
  exact R418.Trap.getVert_rayPrefix _ _ (by omega)

theorem line_reverse {ω : Config} {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ) :
    IsBigeodesic ω (fun i => ℓ (-i)) := by
  intro i
  have hadj : ∀ k : ℕ, grid.Adj (ℓ (-(i + k))) (ℓ (-(i + (k + 1 : ℕ)))) := by
    intro k
    have hh := (line_adj hℓ (-(i + (k + 1 : ℕ)))).symm
    rwa [show -(i + (k + 1 : ℕ)) + 1 = -(i + k) by omega] at hh
  refine ⟨hadj, fun a n => ?_⟩
  let p := segment hℓ (-(i + (a + n : ℕ))) (-(i + a)) (by omega)
  have hp := strip_isGeodesic_reverse (segment_isGeodesic hℓ
    (-(i + (a + n : ℕ))) (-(i + a)) (by omega))
  have hlen : p.length = n := by
    rw [segment_length]
    omega
  have he : raySegment (fun k : ℕ => ℓ (-(i + k))) hadj a n = p.reverse := by
    apply Walk.ext_getVert_le_length
    · rw [Glue.length_raySegment, Walk.length_reverse, hlen]
    · intro k hk
      have hkn : k ≤ n := by simpa only [Glue.length_raySegment] using hk
      rw [getVert_raySegment _ _ _ _ _ hkn,
        Walk.getVert_reverse, hlen]
      rw [segment_getVert hℓ _ _ (by omega) (by omega)]
      congr 1
      omega
  rw [he]
  exact hp

theorem line_shift {ω : Config} {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ) (j : ℤ) :
    IsBigeodesic ω (fun i => ℓ (j + i)) := by
  intro i
  simpa only [add_assoc] using hℓ (j + i)

/-- Uniqueness of finite geodesics identifies the number of edges between two indices. -/
theorem length_eq_index_distance_of_unique {ω : Config}
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {ℓ : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ) (a b : ℤ)
    (p : grid.Walk (ℓ a) (ℓ b)) (hp : IsGeodesic ω p) :
    p.length = (b - a).natAbs := by
  rcases le_total a b with hab | hba
  · have he : p = segment hℓ a b hab :=
      (huniq (ℓ a) (ℓ b)).unique hp (segment_isGeodesic hℓ a b hab)
    rw [he, segment_length]
    omega
  · have he : p.reverse = segment hℓ b a hba :=
      (huniq (ℓ b) (ℓ a)).unique (strip_isGeodesic_reverse hp)
        (segment_isGeodesic hℓ b a hba)
    have hl := congrArg Walk.length he
    rw [Walk.length_reverse, segment_length] at hl
    rw [hl]
    omega

/-- Two parametrizations of the same single line differ by a shift and possibly reversal. -/
theorem line_reparametrize {ω : Config}
    (huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p)
    {ℓ k : ℤ → ℤ × ℤ} (hℓ : IsBigeodesic ω ℓ) (hk : IsBigeodesic ω k)
    (hr : range k ⊆ range ℓ) :
    ∃ j : ℤ, (∀ i, k i = ℓ (j + i)) ∨ (∀ i, k i = ℓ (j - i)) := by
  classical
  let f : ℤ → ℤ := fun i => Function.invFun ℓ (k i)
  have hf : ∀ i, ℓ (f i) = k i := fun i => Function.invFun_eq (hr (mem_range_self i))
  have hdist (i j : ℤ) : (f j - f i).natAbs = (j - i).natAbs := by
    rcases le_total i j with hij | hji
    · let p := (segment hk i j hij).copy (hf i).symm (hf j).symm
      have hh := length_eq_index_distance_of_unique huniq hℓ (f i) (f j) p
        (geodesic_copy _ _ (segment_isGeodesic hk i j hij))
      have hl : p.length = (j - i).toNat := by
        simp only [p, Walk.length_copy, segment_length]
      rw [hl] at hh
      omega
    · let p := (segment hk j i hji).copy (hf j).symm (hf i).symm
      have hh := length_eq_index_distance_of_unique huniq hℓ (f j) (f i) p
        (geodesic_copy _ _ (segment_isGeodesic hk j i hji))
      have hl : p.length = (i - j).toNat := by
        simp only [p, Walk.length_copy, segment_length]
      rw [hl] at hh
      omega
  have h10 := hdist 0 1
  have hsign : f 1 = f 0 + 1 ∨ f 1 = f 0 - 1 := by omega
  refine ⟨f 0, ?_⟩
  rcases hsign with hp | hm
  · left
    intro i
    have h0 := hdist 0 i
    have h1 := hdist 1 i
    have hi : f i = f 0 + i := by omega
    rw [← hi]
    exact (hf i).symm
  · right
    intro i
    have h0 := hdist 0 i
    have h1 := hdist 1 i
    have hi : f i = f 0 - i := by omega
    rw [← hi]
    exact (hf i).symm

end AhlbergHoffman.A2.PartC.RowVelocity
