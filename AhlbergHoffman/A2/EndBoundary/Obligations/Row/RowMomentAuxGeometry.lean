/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.RowMomentAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.NoOccupiedSiteAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.LinkCharge

/-! # Disjoint cell intervals and the charge received by a row link -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- Convex fibers of a cell map separate the closed intervals spanned by different cells. -/
theorem rowMoment_cell_intervals (σ : Plane → ℝ) (U : Set Plane) (K : Plane → ℕ)
    (hc : ∀ u w u', u ∈ U → w ∈ U → u' ∈ U → σ u ≤ σ w → σ w ≤ σ u' →
      K u = K u' → K w = K u)
    {u v u' v' : Plane} (hu : u ∈ U) (hv : v ∈ U) (hu' : u' ∈ U) (hv' : v' ∈ U)
    (huv : K u = K v) (huv' : K u' = K v') (hne : K u ≠ K u') :
    max (σ u) (σ v) < min (σ u') (σ v') ∨
      max (σ u') (σ v') < min (σ u) (σ v) := by
  suffices h : ∀ {a b a' b' : Plane}, a ∈ U → b ∈ U → a' ∈ U → b' ∈ U →
      K a = K b → K a' = K b' → K a ≠ K a' → σ a ≤ σ b → σ a' ≤ σ b' →
      σ b < σ a' ∨ σ b' < σ a by
    rcases le_total (σ u) (σ v) with huvle | huvle <;>
      rcases le_total (σ u') (σ v') with huvle' | huvle'
    · simpa [max_eq_right huvle, min_eq_left huvle, max_eq_right huvle', min_eq_left huvle'] using
        h hu hv hu' hv' huv huv' hne huvle huvle'
    · have hn : K u ≠ K v' := by rwa [← huv']
      simpa [max_eq_right huvle, min_eq_left huvle, max_eq_left huvle', min_eq_right huvle'] using
        h hu hv hv' hu' huv huv'.symm hn huvle huvle'
    · have hn : K v ≠ K u' := by rwa [← huv]
      simpa [max_eq_left huvle, min_eq_right huvle, max_eq_right huvle', min_eq_left huvle'] using
        h hv hu hu' hv' huv.symm huv' hn huvle huvle'
    · have hn : K v ≠ K v' := by rwa [← huv, ← huv']
      simpa [max_eq_left huvle, min_eq_right huvle, max_eq_left huvle', min_eq_right huvle'] using
        h hv hu hv' hu' huv.symm huv'.symm hn huvle huvle'
  intro a b a' b' ha hb ha' hb' hab hab' hne hab_le hab_le'
  by_contra h
  push Not at h
  rcases le_total (σ a) (σ a') with haa' | ha'a
  · exact hne (hc a a' b ha ha' hb haa' h.1 hab).symm
  · have he := hc a' a b' ha' ha hb' ha'a h.2 hab'
    exact hne he

theorem rowMoment_slope_ne (n : ℤ × ℤ) (hn : n ≠ 0) (σ : Plane → ℝ)
    (hσ : ∀ w, σ w = inner ℝ (toPlane (-n.2, n.1)) w / inner ℝ (toPlane n) w)
    {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpu : 0 < inner ℝ (toPlane n) u) (hpv : 0 < inner ℝ (toPlane n) v)
    (hne : u ≠ v) : σ u ≠ σ v := by
  intro he
  have hs : noOccSite_slope n u = noOccSite_slope n v := by
    simpa only [hσ, noOccSite_slope, noOccSite_rot] using he
  have hsσ : ∀ w, noOccSite_slope n w = σ w := fun w => (hσ w).symm
  apply hne
  exact noOccSite_eq_of_slope_eq (a := min (σ u) (σ v) - 1)
    (b := max (σ u) (σ v) + 1) hn
    ⟨hu, hpu, by rw [hsσ]; linarith [min_le_left (σ u) (σ v)],
      by rw [hsσ]; linarith [le_max_left (σ u) (σ v)]⟩
    ⟨hv, hpv, by rw [hsσ]; linarith [min_le_right (σ u) (σ v)],
      by rw [hsσ]; linarith [le_max_right (σ u) (σ v)]⟩ hs

/-- The charge received by one link, summed over all consecutive row pairs. -/
theorem rowMoment_incoming_le
    (ω : Config) (hω : IsMetricConfig ω)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (d : Config → ℤ × ℤ → Plane)
    (hdir : ∀ z, IsOccupied ω z →
      dir (fun k : ℕ => q ω z k) = {d ω z} ∧
      dir (fun k : ℕ => q ω z (-(k : ℤ))) = {-(d ω z)})
    (hqr : ∀ z, IsOccupied ω z → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      (fun k : ℕ => q ω z (s * k)) ∈ rays ω z)
    (Bf : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBb : ∀ z s, IsOccupied ω z → (s = 1 ∨ s = -1) →
      IsBusemann ω (fun k : ℕ => q ω z (s * k)) (Bf z s ω))
    (n : ℤ × ℤ) (hn : n ≠ 0) (τ : ℤ × ℤ) (hτ : τ = (-n.2, n.1))
    (σ : Plane → ℝ) (hσ : ∀ w, σ w = inner ℝ (toPlane τ) w / inner ℝ (toPlane n) w)
    (U : Set Plane) (hU : ∀ u ∈ U, 0 < inner ℝ (toPlane n) u)
    (K : Plane → ℕ)
    (hK : ∀ u w u', u ∈ U → w ∈ U → u' ∈ U → σ u ≤ σ w → σ w ≤ σ u' →
      K u = K u' → K w = K u)
    (Ret : Config → ℤ → Prop)
    (hRet : ∀ ω i, Ret ω i ↔ IsOccupied ω (i • τ) ∧ d ω (i • τ) ∈ U ∧
      ∀ l : ℤ, i < l → IsOccupied ω (l • τ) → d ω (l • τ) ≠ d ω (i • τ)) :
    ∑' p : ℤ × ℤ, rowMoment_charge Ret (fun ω i => K (d ω (i • τ)))
      (fun ω i j t => ENNReal.ofReal
        (|Bf (j • τ) 1 ω (t • τ) ((t + 1) • τ) - Bf (i • τ) 1 ω (t • τ) ((t + 1) • τ)| +
        |Bf (j • τ) (-1) ω (t • τ) ((t + 1) • τ) - Bf (i • τ) (-1) ω (t • τ) ((t + 1) • τ)|))
      ω p.1 p.2 0 ≤ ENNReal.ofReal (4 * (passageTime ω 0 τ : ℝ)) := by
  classical
  let D : Config → ℤ → ℕ := fun ω i => K (d ω (i • τ))
  let V : Config → ℤ → ℤ → ℤ → ℝ≥0∞ := fun ω i j t => ENNReal.ofReal
    (|Bf (j • τ) 1 ω (t • τ) ((t + 1) • τ) - Bf (i • τ) 1 ω (t • τ) ((t + 1) • τ)| +
    |Bf (j • τ) (-1) ω (t • τ) ((t + 1) • τ) - Bf (i • τ) (-1) ω (t • τ) ((t + 1) • τ)|)
  change ∑' p : ℤ × ℤ, rowMoment_charge Ret D V ω p.1 p.2 0 ≤ _
  apply ENNReal.summable.tsum_le_of_sum_le
  intro s
  let a := s.filter (fun p => rowMoment_pair Ret D ω p.1 p.2 ∧ p.1 ≤ 0 ∧ 0 < p.2)
  have ha (c : a) : rowMoment_pair Ret D ω c.val.1 c.val.2 ∧ c.val.1 ≤ 0 ∧ 0 < c.val.2 :=
    (Finset.mem_filter.1 c.property).2
  have hR (c : a) (b : Bool) : Ret ω ((if b then c.val.2 else c.val.1) : ℤ) := by
    cases b
    · exact (ha c).1.1
    · exact (ha c).1.2.1
  have ho (c : a) (b : Bool) := (hRet ω _).1 (hR c b) |>.1
  have hu (c : a) (b : Bool) := (hRet ω _).1 (hR c b) |>.2.1
  let u : a → Plane := fun c => d ω (c.val.1 • τ)
  let v : a → Plane := fun c => d ω (c.val.2 • τ)
  have hnorm (c : a) (b : Bool) : ‖d ω ((if b then c.val.2 else c.val.1) • τ)‖ = 1 := by
    have he := (hdir _ (ho c b)).1
    have hm : d ω ((if b then c.val.2 else c.val.1) • τ) ∈
        dir (fun k : ℕ => q ω ((if b then c.val.2 else c.val.1) • τ) k) := by
      rw [he]; exact Set.mem_singleton _
    exact hm.1
  have hne (c : a) : σ (u c) ≠ σ (v c) := by
    apply rowMoment_slope_ne n hn σ (by simpa only [hτ] using hσ)
      (hnorm c false) (hnorm c true) (hU _ (hu c false)) (hU _ (hu c true))
    exact Ne.symm (((hRet ω _).1 (hR c false)).2.2 c.val.2 (ha c).1.2.2.1 (ho c true))
  have hdisj (c c' : a) (hne' : c ≠ c') :
      max (σ (u c)) (σ (v c)) < min (σ (u c')) (σ (v c')) ∨
      max (σ (u c')) (σ (v c')) < min (σ (u c)) (σ (v c)) := by
    apply rowMoment_cell_intervals σ U K hK (hu c false) (hu c true)
      (hu c' false) (hu c' true) (ha c).1.2.2.2.1.symm (ha c').1.2.2.2.1.symm
    intro he
    obtain ⟨hi, hj⟩ := rowMoment_pair_unique Ret D (ha c).1 (ha c').1
      (ha c).2.1 (ha c).2.2 (ha c').2.1 (ha c').2.2 he
    apply hne'
    apply Subtype.ext
    exact Prod.ext hi hj
  have hr (c : a) (b : Bool) (sg : ℤ) (hsg : sg = 1 ∨ sg = -1) :
      (fun k : ℕ => q ω ((if b then c.val.2 else c.val.1) • τ) (sg * k)) ∈
        rays ω (q ω ((if b then c.val.2 else c.val.1) • τ) 0) := by
    have hh := hqr _ (ho c b) sg hsg
    have hh0 := hh.1
    simp only [Nat.cast_zero, mul_zero] at hh0
    rwa [hh0]
  have hb := sum_abs_busemann_pairs_le ω hω n hn σ (by simpa only [hτ] using hσ)
    (fun c : a => fun k : ℕ => q ω (c.val.1 • τ) (1 * k))
    (fun c : a => fun k : ℕ => q ω (c.val.2 • τ) (1 * k))
    (fun c : a => fun k : ℕ => q ω (c.val.1 • τ) ((-1) * k))
    (fun c : a => fun k : ℕ => q ω (c.val.2 • τ) ((-1) * k))
    (fun c => Bf (c.val.1 • τ) 1 ω) (fun c => Bf (c.val.2 • τ) 1 ω)
    (fun c => Bf (c.val.1 • τ) (-1) ω) (fun c => Bf (c.val.2 • τ) (-1) ω) u v
    (fun c => hr c false 1 (Or.inl rfl)) (fun c => hr c true 1 (Or.inl rfl))
    (fun c => hr c false (-1) (Or.inr rfl)) (fun c => hr c true (-1) (Or.inr rfl))
    (fun c => hBb _ _ (ho c false) (Or.inl rfl))
    (fun c => hBb _ _ (ho c true) (Or.inl rfl))
    (fun c => hBb _ _ (ho c false) (Or.inr rfl))
    (fun c => hBb _ _ (ho c true) (Or.inr rfl))
    (fun c => by simpa [u, v] using (hdir _ (ho c false)).1)
    (fun c => by simpa [u, v] using (hdir _ (ho c true)).1)
    (fun c => by simpa [u, v] using (hdir _ (ho c false)).2)
    (fun c => by simpa [u, v] using (hdir _ (ho c true)).2)
    (fun c => ⟨hU _ (hu c false), hU _ (hu c true)⟩)
    (fun c => min (σ (u c)) (σ (v c))) (fun c => max (σ (u c)) (σ (v c)))
    (fun c => ⟨min_le_left _ _, le_max_left _ _, min_le_right _ _, le_max_right _ _⟩)
    hne hdisj 0 τ
  calc
    ∑ p ∈ s, rowMoment_charge Ret D V ω p.1 p.2 0 =
        ∑ p ∈ a, V ω p.1 p.2 0 := by
      simp only [a, Finset.sum_filter, rowMoment_charge]
    _ = ∑ c : a, V ω c.val.1 c.val.2 0 := (Finset.sum_coe_sort a _).symm
    _ = ENNReal.ofReal (∑ c : a,
        (|Bf (c.val.2 • τ) 1 ω 0 τ - Bf (c.val.1 • τ) 1 ω 0 τ| +
        |Bf (c.val.2 • τ) (-1) ω 0 τ - Bf (c.val.1 • τ) (-1) ω 0 τ|)) := by
      simp only [V, zero_zsmul, zero_add, one_zsmul]
      exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

end AhlbergHoffman.A2.EndBoundary
