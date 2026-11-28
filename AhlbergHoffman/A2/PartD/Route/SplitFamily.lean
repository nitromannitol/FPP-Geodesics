/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Infra.SplitMeasure
public import AhlbergHoffman.A2.PartD.Infra.SplitMeasureUniq
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartC.StabilityAux

/-!
# The equal-splitting family

Existence and uniqueness of the equal-splitting measure `M_v^ω` on the rays from `v`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace AhlbergHoffman.A2.PartD

private theorem splitFam_cyl_len {ω : Config} {u : ℤ × ℤ} {l : List (ℤ × ℤ)} {g h : ℕ → ℤ × ℤ}
    (hg : g ∈ cyl ω u l) (hh : h ∈ cyl ω u l) : g l.length = h l.length := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · rw [h0, hg.1.1, hh.1.1]
  · obtain ⟨i, hi⟩ : ∃ i, l.length = i + 1 := ⟨l.length - 1, by omega⟩
    rw [hi, hg.2 i (by omega), hh.2 i (by omega)]

private theorem splitFam_cyl_snoc {ω : Config} {u : ℤ × ℤ} {l : List (ℤ × ℤ)} {a : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ cyl ω u (l ++ [a])) : g ∈ cyl ω u l ∧ g (l.length + 1) = a := by
  refine ⟨⟨hg.1, fun i hi => ?_⟩, ?_⟩
  · rw [hg.2 i (by simp; omega), List.getElem_append_left hi]
  · rw [hg.2 l.length (by simp)]; simp

private theorem splitFam_cyl_eq (ω : Config) (u : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    cyl ω u l = {g | g 0 = u ∧ ∀ i (hi : i < l.length), g (i + 1) = l[i]} ∩ rays ω u := by
  ext g
  constructor
  · intro hg; exact ⟨⟨hg.1.1, hg.2⟩, hg.1⟩
  · intro hg; exact ⟨hg.2, hg.1.2⟩

private theorem splitFam_support (ω : Config) (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (h0 : g 0 = u)
    (h : ∀ n : ℕ, (cyl ω u ((List.range n).map fun i => g (i + 1))).Nonempty) : g ∈ rays ω u := by
  choose H hH using h
  have hagree : ∀ n i, i ≤ n → H n i = g i := by
    intro n i hi
    rcases i with _ | i
    · rw [(hH n).1.1, h0]
    · have := (hH n).2 i (by simp; omega)
      simpa using this
  have hlim : Tendsto H atTop (nhds g) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (hagree n i hn).symm
  exact (AhlbergHoffman.A2.PartA.isCompact_rays ω u).isClosed.mem_of_tendsto hlim
    (Eventually.of_forall fun n => (hH n).1)

private theorem splitFam_exists (ω : Config) (hω : IsMetricConfig ω) (u : ℤ × ℤ) :
    ∃ m : Measure (ℕ → ℤ × ℤ), IsSplitMeasure ω u m := by
  have hnil : (cyl ω u []).Nonempty := by
    obtain ⟨g, hg⟩ := AhlbergHoffman.A2.PartA.rays_nonempty hω u
    exact ⟨g, hg, fun i hi => by simp at hi⟩
  have hpre : ∀ l a, (cyl ω u (l ++ [a])).Nonempty → (cyl ω u l).Nonempty := by
    rintro l a ⟨g, hg⟩
    exact ⟨g, (splitFam_cyl_snoc hg).1⟩
  have hfin : ∀ l, (cyl ω u l).Nonempty → {a | (cyl ω u (l ++ [a])).Nonempty}.Finite := by
    intro l ⟨g0, hg0⟩
    refine (AhlbergHoffman.A2.PartC.grid_neighborSet_finite (g0 l.length)).subset ?_
    rintro a ⟨g, hg⟩
    obtain ⟨hg1, hg2⟩ := splitFam_cyl_snoc hg
    have hadj := hg1.1.2.1 l.length
    rw [hg2, splitFam_cyl_len hg1 hg0] at hadj
    exact hadj
  have hne : ∀ l, (cyl ω u l).Nonempty → {a | (cyl ω u (l ++ [a])).Nonempty}.Nonempty := by
    intro l ⟨g, hg⟩
    refine ⟨g (l.length + 1), g, hg.1, fun i hi => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i < l.length
    · rw [hg.2 i hil, List.getElem_append_left hil]
    · have : i = l.length := by omega
      subst this; simp
  obtain ⟨m, hm, hnull, hcyl⟩ := exists_equalSplit_measure u (fun l => (cyl ω u l).Nonempty)
    hnil hpre hfin hne
  have hsub : {g : ℕ → ℤ × ℤ | g 0 = u ∧ ∀ n : ℕ,
      (cyl ω u ((List.range n).map fun i => g (i + 1))).Nonempty} ⊆ rays ω u :=
    fun g hg => splitFam_support ω u g hg.1 hg.2
  have hr : m (rays ω u)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hsub) hnull
  refine ⟨m, hm, hr, fun P hP => ?_⟩
  rw [splitFam_cyl_eq, measure_inter_conull hr]
  exact hcyl P hP

theorem exists_splitFamily_proof :
    ∃ M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ),
      ∀ ω : Config, IsMetricConfig ω → ∀ u : ℤ × ℤ, IsSplitMeasure ω u (M ω u) := by
  classical
  have : ∀ (ω : Config) (u : ℤ × ℤ), ∃ μ : ProbabilityMeasure (ℕ → ℤ × ℤ),
      IsMetricConfig ω → IsSplitMeasure ω u μ := by
    intro ω u
    by_cases hω : IsMetricConfig ω
    · obtain ⟨m, hm⟩ := splitFam_exists ω hω u
      have := hm.1
      exact ⟨⟨m, hm.1⟩, fun _ => hm⟩
    · exact ⟨⟨Measure.dirac (fun _ => 0), inferInstance⟩, fun h => absurd h hω⟩
  choose M hM using this
  exact ⟨M, fun ω hω u => hM ω u hω⟩

open Classical in
private theorem splitFam_mass {ω : Config} {u : ℤ × ℤ} {m : Measure (ℕ → ℤ × ℤ)}
    (hm : IsSplitMeasure ω u m) (a : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    m {g | g 0 = a ∧ ∀ i (hi : i < l.length), g (i + 1) = l[i]} =
      if a = u then (if hl : (cyl ω u l).Nonempty then splitMass ω u l hl else 0) else 0 := by
  by_cases ha : a = u
  · subst ha
    rw [ite_eq_left_iff.2 (fun h => absurd rfl h), ← measure_inter_conull (s := {g : ℕ → ℤ × ℤ | g 0 = a ∧ ∀ i (hi : i < l.length),
      g (i + 1) = l[i]}) hm.2.1, ← splitFam_cyl_eq]
    by_cases hne : (cyl ω a l).Nonempty
    · rw [dite_eq_left hne]; exact hm.2.2 l hne
    · rw [dite_eq_right hne, not_nonempty_iff_eq_empty.1 hne]; simp
  · rw [ite_eq_right_iff.2 (fun h => absurd h ha)]
    refine measure_mono_null (fun g hg => ?_) hm.2.1
    intro hgr
    exact ha (hg.1.symm.trans hgr.1)

theorem isSplitMeasure_unique_proof {ω : Config} {u : ℤ × ℤ} {m m' : Measure (ℕ → ℤ × ℤ)}
    (hm : IsSplitMeasure ω u m) (hm' : IsSplitMeasure ω u m') : m = m' := by
  have := hm.1
  have := hm'.1
  refine measure_eq_of_cylinder_eq (by simp) fun a l => ?_
  rw [splitFam_mass hm, splitFam_mass hm']

end AhlbergHoffman.A2.PartD
