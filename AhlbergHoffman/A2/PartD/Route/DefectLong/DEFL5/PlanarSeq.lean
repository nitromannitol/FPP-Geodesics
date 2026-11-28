/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.PlanarDefs
public import AhlbergHoffman.Infra.Planar.Strip
public import AhlbergHoffman.Infra.RayGlue
import Mathlib.Tactic.Linarith

/-!
# End order for a general strip coordinate (DEFL5)

For coordinates `s` (along the normal) and `u` (along the tangent) on `ℤ²` such that `s` changes by at
most one along an edge and two walks crossing a strip `N ≤ s ≤ M` between alternating boundary points
meet (`StripData`), the end order of rays going to `s = +∞`, its totality for rays with disjoint tails
and its dependence on tails only (a copy of the first-coordinate theory of `Infra/Planar/Strip`).
-/

@[expose] public section

open Filter Set SimpleGraph
open scoped Topology

namespace AhlbergHoffman.A2.PartD

/-- The strip crossing property for the coordinates `s`, `u`. -/
structure StripData (s u : ℤ × ℤ → ℤ) : Prop where
  inj : ∀ x y : ℤ × ℤ, s x = s y → u x = u y → x = y
  step : ∀ x y : ℤ × ℤ, grid.Adj x y → s y ≤ s x + 1 ∧ s x ≤ s y + 1
  strip : ∀ {p p' q q' : ℤ × ℤ} (P : grid.Walk p p') (Q : grid.Walk q q') {N M : ℤ},
    (∀ v ∈ P.support, N ≤ s v ∧ s v ≤ M) → (∀ v ∈ Q.support, N ≤ s v ∧ s v ≤ M) →
    s p = N → s q = N → s p' = M → s q' = M → u p < u q → u q' < u p' →
    ∃ v, v ∈ P.support ∧ v ∈ Q.support

/-- The first vertex of `f` on the line `s = M`. -/
noncomputable def firstHitG (s : ℤ × ℤ → ℤ) (f : ℕ → ℤ × ℤ) (M : ℤ) : ℤ × ℤ :=
  f (sInf {k | s (f k) = M})

/-- The end order for the coordinates `s`, `u`. -/
def EventuallyBelowG (s u : ℤ × ℤ → ℤ) (f g : ℕ → ℤ × ℤ) : Prop :=
  ∀ᶠ M in atTop, u (firstHitG s f M) < u (firstHitG s g M)

section Seq

variable {s u : ℤ × ℤ → ℤ} (D : StripData s u) {f g : ℕ → ℤ × ℤ}

include D in
theorem seq_ivt_up' (hf : ∀ n, grid.Adj (f n) (f (n + 1))) {i : ℕ} {M : ℤ} (hi : s (f i) ≤ M) :
    ∀ j, i ≤ j → M ≤ s (f j) → ∃ n, i ≤ n ∧ n ≤ j ∧ s (f n) = M := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro h; exact ⟨i, le_rfl, le_rfl, le_antisymm hi h⟩
  | succ j hij ih =>
    intro hj
    by_cases h : M ≤ s (f j)
    · obtain ⟨n, h1, h2, h3⟩ := ih h
      exact ⟨n, h1, by omega, h3⟩
    · have := D.step _ _ (hf j)
      exact ⟨j + 1, by omega, le_rfl, by omega⟩

include D in
theorem exists_hit' (hf : ∀ n, grid.Adj (f n) (f (n + 1)))
    (hs : Tendsto (fun n => s (f n)) atTop atTop) {M : ℤ} (hM : s (f 0) ≤ M) :
    ∃ n, s (f n) = M := by
  obtain ⟨n₁, hn₁⟩ := (tendsto_atTop.1 hs M).exists_forall_of_atTop
  obtain ⟨n, -, -, h⟩ := seq_ivt_up' D hf hM n₁ (Nat.zero_le _) (hn₁ n₁ le_rfl)
  exact ⟨n, h⟩

include D in
/-- The first hit of a line: its index, its value, and the walk stays below before it. -/
theorem firstHitG_spec (hf : ∀ n, grid.Adj (f n) (f (n + 1)))
    (hs : Tendsto (fun n => s (f n)) atTop atTop) {M : ℤ} (hM : s (f 0) ≤ M) :
    ∃ μ, firstHitG s f M = f μ ∧ s (f μ) = M ∧ ∀ n < μ, s (f n) < M := by
  have hne : {n | s (f n) = M}.Nonempty := exists_hit' D hf hs hM
  refine ⟨sInf {n | s (f n) = M}, rfl, Nat.sInf_mem hne, fun n hn => ?_⟩
  by_contra h
  simp only [not_lt] at h
  obtain ⟨m, -, hm, hmM⟩ := seq_ivt_up' D hf hM n (Nat.zero_le _) h
  exact Nat.notMem_of_lt_sInf (lt_of_le_of_lt hm hn) hmM

include D in
/-- The last visit of a line, for a walk going to `s = +∞`. -/
theorem exists_lastVisit' (hf : ∀ n, grid.Adj (f n) (f (n + 1)))
    (hs : Tendsto (fun n => s (f n)) atTop atTop) {N : ℤ} {i : ℕ} (hi : s (f i) ≤ N) :
    ∃ lv, i ≤ lv ∧ s (f lv) = N ∧ ∀ n, lv < n → N < s (f n) := by
  obtain ⟨n₁, hn₁⟩ := (tendsto_atTop.1 hs (N + 1)).exists_forall_of_atTop
  have hex : ∃ n, s (f n) = N ∧ i ≤ n := by
    obtain ⟨n, h1, -, h⟩ := seq_ivt_up' D hf hi (max i n₁) (le_max_left _ _)
      (by have := hn₁ (max i n₁) (le_max_right _ _); omega)
    exact ⟨n, h, h1⟩
  have hbound : ∀ n, s (f n) = N → n < n₁ := fun n hn => by
    by_contra h; simp only [not_lt] at h; have := hn₁ n h; omega
  classical
  let lv := Nat.findGreatest (fun n => s (f n) = N ∧ i ≤ n) n₁
  obtain ⟨n, hn, hin⟩ := hex
  have hlv : s (f lv) = N ∧ i ≤ lv :=
    Nat.findGreatest_spec (P := fun n => s (f n) = N ∧ i ≤ n) (hbound n hn).le ⟨hn, hin⟩
  refine ⟨lv, hlv.2, hlv.1, fun m hm => ?_⟩
  by_contra h
  simp only [not_lt] at h
  by_cases hm1 : m ≤ n₁
  · by_cases hmN : s (f m) = N
    · exact Nat.findGreatest_is_greatest (P := fun n => s (f n) = N ∧ i ≤ n) hm hm1
        ⟨hmN, by omega⟩
    · obtain ⟨k, hk1, hk2, hk3⟩ := seq_ivt_up' D hf (show s (f m) ≤ N by omega) n₁ hm1
        (by have := hn₁ n₁ le_rfl; omega)
      have hk : k ≤ n₁ := hk2
      exact Nat.findGreatest_is_greatest (P := fun n => s (f n) = N ∧ i ≤ n)
        (show lv < k by omega) hk ⟨hk3, by omega⟩
  · have := hn₁ m (by omega); omega

include D in
/-- After the last visits of a common far line, the end order of two rays with disjoint tails is the
order of those last visits. -/
theorem eventuallyBelowG_of_lastVisit
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hfs : Tendsto (fun n => s (f n)) atTop atTop) (hgs : Tendsto (fun n => s (g n)) atTop atTop)
    {N : ℤ} {lf lg : ℕ} (hlf : s (f lf) = N) (hlg : s (g lg) = N)
    (hf' : ∀ n, lf < n → N < s (f n)) (hg' : ∀ n, lg < n → N < s (g n))
    (hdisj : ∀ i j, lf ≤ i → lg ≤ j → f i ≠ g j) (hlt : u (f lf) < u (g lg)) :
    EventuallyBelowG s u f g := by
  obtain ⟨Af, hAf⟩ := Planar.exists_bound_range (fun n => s (f n)) lf
  obtain ⟨Ag, hAg⟩ := Planar.exists_bound_range (fun n => s (g n)) lg
  filter_upwards [eventually_ge_atTop (max (max Af Ag) (max (s (f 0)) (s (g 0))))] with M hM
  obtain ⟨μf, hμf, hμf1, hμf2⟩ := firstHitG_spec D hf hfs (M := M) (by omega)
  obtain ⟨μg, hμg, hμg1, hμg2⟩ := firstHitG_spec D hg hgs (M := M) (by omega)
  have hNAf := hAf lf le_rfl
  have hNAg := hAg lg le_rfl
  have hμlf : lf < μf := by
    by_contra h; simp only [not_lt] at h; have := hAf μf h; omega
  have hμlg : lg < μg := by
    by_contra h; simp only [not_lt] at h; have := hAg μg h; omega
  show u (firstHitG s f M) < u (firstHitG s g M)
  rw [hμf, hμg]
  have hne : f μf ≠ g μg := hdisj _ _ hμlf.le hμlg.le
  rcases lt_trichotomy (u (f μf)) (u (g μg)) with h | h | h
  · exact h
  · exact absurd (D.inj _ _ (hμf1.trans hμg1.symm) h) hne
  · exfalso
    let P := Planar.seqWalk f hf lf (μf - lf)
    let Q := Planar.seqWalk g hg lg (μg - lg)
    have ePf : lf + (μf - lf) = μf := by omega
    have ePg : lg + (μg - lg) = μg := by omega
    have hPs : ∀ v ∈ P.support, N ≤ s v ∧ s v ≤ M := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := (Planar.mem_support_seqWalk_iff f hf lf (μf - lf)).1 hv
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [hlf]; omega
      · have h1 := hf' (lf + j) (by omega)
        rcases Nat.lt_or_ge (lf + j) μf with h2 | h2
        · have := hμf2 _ h2; omega
        · have : lf + j = μf := by omega
          rw [this]; omega
    have hQs : ∀ v ∈ Q.support, N ≤ s v ∧ s v ≤ M := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := (Planar.mem_support_seqWalk_iff g hg lg (μg - lg)).1 hv
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [hlg]; omega
      · have h1 := hg' (lg + j) (by omega)
        rcases Nat.lt_or_ge (lg + j) μg with h2 | h2
        · have := hμg2 _ h2; omega
        · have : lg + j = μg := by omega
          rw [this]; omega
    obtain ⟨v, hvP, hvQ⟩ := D.strip P Q hPs hQs hlf hlg
      (by rw [ePf]; exact hμf1) (by rw [ePg]; exact hμg1) hlt (by rw [ePf, ePg]; exact h)
    obtain ⟨j, hj, rfl⟩ := (Planar.mem_support_seqWalk_iff f hf lf (μf - lf)).1 hvP
    obtain ⟨k, hk, hk'⟩ := (Planar.mem_support_seqWalk_iff g hg lg (μg - lg)).1 hvQ
    exact hdisj (lf + j) (lg + k) (by omega) (by omega) hk'.symm

include D in
theorem eventuallyBelowG_or
    (hf : ∀ n, grid.Adj (f n) (f (n + 1))) (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hfs : Tendsto (fun n => s (f n)) atTop atTop) (hgs : Tendsto (fun n => s (g n)) atTop atTop)
    (hfg : ∃ n₀, ∀ i j, n₀ ≤ i → n₀ ≤ j → f i ≠ g j) :
    EventuallyBelowG s u f g ∨ EventuallyBelowG s u g f := by
  obtain ⟨n₀, hn₀⟩ := hfg
  obtain ⟨Bf, hBf⟩ := Planar.exists_bound_range (fun n => s (f n)) n₀
  obtain ⟨Bg, hBg⟩ := Planar.exists_bound_range (fun n => s (g n)) n₀
  set N := max Bf Bg with hN
  obtain ⟨lf, -, hlf, hf'⟩ := exists_lastVisit' D hf hfs (N := N) (i := 0)
    (by have := hBf 0 (Nat.zero_le _); omega)
  obtain ⟨lg, -, hlg, hg'⟩ := exists_lastVisit' D hg hgs (N := N) (i := 0)
    (by have := hBg 0 (Nat.zero_le _); omega)
  have hlf0 : n₀ ≤ lf := by
    by_contra h; simp only [not_le] at h; have := hBf lf h.le; omega
  have hlg0 : n₀ ≤ lg := by
    by_contra h; simp only [not_le] at h; have := hBg lg h.le; omega
  have hdisj : ∀ i j, lf ≤ i → lg ≤ j → f i ≠ g j := fun i j hi hj =>
    hn₀ i j (hlf0.trans hi) (hlg0.trans hj)
  have hne : f lf ≠ g lg := hdisj _ _ le_rfl le_rfl
  rcases lt_trichotomy (u (f lf)) (u (g lg)) with h | h | h
  · exact Or.inl (eventuallyBelowG_of_lastVisit D hf hg hfs hgs hlf hlg hf' hg' hdisj h)
  · exact absurd (D.inj _ _ (hlf.trans hlg.symm) h) hne
  · exact Or.inr (eventuallyBelowG_of_lastVisit D hg hf hgs hfs hlg hlf hg' hf'
      (fun i j hi hj h => hdisj j i hj hi h.symm) h)

include D in
/-- First hits of distant lines only see the tail. -/
theorem firstHitG_eventually_eq_of_tail {f' : ℕ → ℤ × ℤ}
    (hf : ∀ n, grid.Adj (f n) (f (n + 1)))
    (hfs : Tendsto (fun n => s (f n)) atTop atTop)
    (hff' : ∃ i j : ℕ, ∀ n, f (i + n) = f' (j + n)) :
    ∀ᶠ M in atTop, firstHitG s f M = firstHitG s f' M := by
  obtain ⟨i, j, hij⟩ := hff'
  obtain ⟨Af, hAf⟩ := Planar.exists_bound_range (fun n => s (f n)) i
  obtain ⟨Af', hAf'⟩ := Planar.exists_bound_range (fun n => s (f' n)) j
  filter_upwards [eventually_ge_atTop (max (max Af Af') (s (f 0)))] with M hM
  obtain ⟨μ, hμ, hμ1, hμ2⟩ := firstHitG_spec D hf hfs (M := M) (by omega)
  have hμi : i < μ := by
    by_contra h; simp only [not_lt] at h; have := hAf μ h; omega
  have hset : sInf {n | s (f' n) = M} = j + (μ - i) := by
    apply le_antisymm
    · apply Nat.sInf_le
      show s (f' (j + (μ - i))) = M
      rw [← hij, show i + (μ - i) = μ by omega, hμ1]
    · apply le_csInf ⟨j + (μ - i), by
        show s (f' (j + (μ - i))) = M
        rw [← hij, show i + (μ - i) = μ by omega, hμ1]⟩
      intro m hm
      by_contra h
      simp only [not_le] at h
      rcases Nat.lt_or_ge m j with hmj | hmj
      · have := hAf' m hmj.le; simp only [Set.mem_ofPred_eq] at hm this; omega
      · have h1 : f' m = f (i + (m - j)) := by rw [hij, show j + (m - j) = m by omega]
        simp only [Set.mem_ofPred_eq] at hm
        rw [h1] at hm
        have := hμ2 (i + (m - j)) (by omega)
        omega
  rw [hμ]
  simp only [firstHitG, hset, ← hij, show i + (μ - i) = μ by omega]

include D in
theorem eventuallyBelowG_congr_left {f' : ℕ → ℤ × ℤ}
    (hf : ∀ n, grid.Adj (f n) (f (n + 1)))
    (hfs : Tendsto (fun n => s (f n)) atTop atTop)
    (hff' : ∃ i j : ℕ, ∀ n, f (i + n) = f' (j + n)) :
    EventuallyBelowG s u f g ↔ EventuallyBelowG s u f' g := by
  have h := firstHitG_eventually_eq_of_tail D hf hfs hff'
  constructor
  · intro h1; filter_upwards [h1, h] with M h1 h2; rwa [← h2]
  · intro h1; filter_upwards [h1, h] with M h1 h2; rwa [h2]

include D in
theorem eventuallyBelowG_congr_right {g' : ℕ → ℤ × ℤ}
    (hg : ∀ n, grid.Adj (g n) (g (n + 1)))
    (hgs : Tendsto (fun n => s (g n)) atTop atTop)
    (hgg' : ∃ i j : ℕ, ∀ n, g (i + n) = g' (j + n)) :
    EventuallyBelowG s u f g ↔ EventuallyBelowG s u f g' := by
  have h := firstHitG_eventually_eq_of_tail D hg hgs hgg'
  constructor
  · intro h1; filter_upwards [h1, h] with M h1 h2; rwa [← h2]
  · intro h1; filter_upwards [h1, h] with M h1 h2; rwa [h2]

end Seq

end AhlbergHoffman.A2.PartD
