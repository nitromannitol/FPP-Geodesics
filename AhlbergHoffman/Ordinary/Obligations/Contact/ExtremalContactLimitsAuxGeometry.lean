/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Config
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Ordinary.Core.Terminal

/-!
# Extremal ordinary limits: filters, sequences and diagonal extraction

Source: Part I, Sections 7 and 8 (compactness of terminals; the least and greatest
values `l_ab, u_ab` are the liminf and limsup and are attained diagonally).

* `isCountablyGenerated_toContact`: for compact `K` the filter `z → K` has a countable basis (the tails);
* `exists_seq_tendsto_limsup`, `exists_seq_tendsto_liminf`: along a countably generated nontrivial filter a bounded
  real function has a sequence in the filter whose values tend to the limsup (resp. liminf);
* `abs_diff_le`: the differences `T(a, z) - T(b, z)` are bounded by `T(a, b)`;
* `exists_subseq_isContactLimit`: a sequence of terminals tending to `K` has a subsequence along which the
  differences converge at every pair (a diagonal extraction), so that the limit is an ordinary limit.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.ExtremalContactLimitsAux

/-- For compact `K` the filter `z → K` of terminals is countably generated (the tails of Part I, Section 7). -/
theorem isCountablyGenerated_toContact {K : Set Plane} (hK : IsCompact K) :
    (toContact K).IsCountablyGenerated := by
  have hcof : (cofinite : Filter (ℤ × ℤ)).IsCountablyGenerated := by
    rw [← (Encodable.encode_injective (α := ℤ × ℤ)).comap_cofinite_eq, Nat.cofinite_eq_atTop]
    infer_instance
  have hnhds : (𝓝ˢ K).IsCountablyGenerated := by
    have hb : (𝓝ˢ K).HasBasis (fun _ : ℕ => True) fun n : ℕ => Metric.thickening (1 / ((n : ℝ) + 1)) K :=
      (Metric.hasBasis_nhdsSet_thickening hK).to_hasBasis
        (fun δ hδ => by
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
          exact ⟨n, trivial, Metric.thickening_mono hn.le K⟩)
        (fun n _ => ⟨1 / ((n : ℝ) + 1), by positivity, subset_rfl⟩)
    exact hb.isCountablyGenerated
  unfold toContact
  infer_instance

/-- Along a countably generated nontrivial filter a bounded real function has a sequence in the filter whose values
tend to the limsup. -/
theorem exists_seq_tendsto_limsup {α : Type*} {F : Filter α} [F.NeBot] [F.IsCountablyGenerated]
    (f : α → ℝ) (hu : IsBoundedUnder (· ≤ ·) F f) (hl : IsBoundedUnder (· ≥ ·) F f) :
    ∃ z : ℕ → α, Tendsto z atTop F ∧ Tendsto (fun n => f (z n)) atTop (𝓝 (limsup f F)) := by
  obtain ⟨B, hB⟩ := F.exists_antitone_basis
  have hpick : ∀ n : ℕ, ∃ a, a ∈ B n ∧ limsup f F - 1 / ((n : ℝ) + 1) < f a := by
    intro n
    have hfreq : ∃ᶠ a in F, limsup f F - 1 / ((n : ℝ) + 1) < f a :=
      frequently_lt_of_lt_limsup hl.isCoboundedUnder_le (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    obtain ⟨a, ha, hfa⟩ := (hfreq.and_eventually (hB.mem_of_mem (i := n) trivial)).exists
    exact ⟨a, hfa, ha⟩
  choose z hzB hzf using hpick
  have hz : Tendsto z atTop F := hB.tendsto hzB
  refine ⟨z, hz, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · have ht : Tendsto (fun n : ℕ => limsup f F - 1 / ((n : ℝ) + 1)) atTop (𝓝 (limsup f F)) := by
      have h := (tendsto_const_nhds (x := limsup f F)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at h
    filter_upwards [ht.eventually_const_lt ha] with n hn using hn.trans (hzf n)
  · exact hz.eventually (eventually_lt_of_limsup_lt ha hu)

/-- Along a countably generated nontrivial filter a bounded real function has a sequence in the filter whose values
tend to the liminf. -/
theorem exists_seq_tendsto_liminf {α : Type*} {F : Filter α} [F.NeBot] [F.IsCountablyGenerated]
    (f : α → ℝ) (hu : IsBoundedUnder (· ≤ ·) F f) (hl : IsBoundedUnder (· ≥ ·) F f) :
    ∃ z : ℕ → α, Tendsto z atTop F ∧ Tendsto (fun n => f (z n)) atTop (𝓝 (liminf f F)) := by
  obtain ⟨B, hB⟩ := F.exists_antitone_basis
  have hpick : ∀ n : ℕ, ∃ a, a ∈ B n ∧ f a < liminf f F + 1 / ((n : ℝ) + 1) := by
    intro n
    have hfreq : ∃ᶠ a in F, f a < liminf f F + 1 / ((n : ℝ) + 1) :=
      frequently_lt_of_liminf_lt hu.isCoboundedUnder_ge (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
    obtain ⟨a, ha, hfa⟩ := (hfreq.and_eventually (hB.mem_of_mem (i := n) trivial)).exists
    exact ⟨a, hfa, ha⟩
  choose z hzB hzf using hpick
  have hz : Tendsto z atTop F := hB.tendsto hzB
  refine ⟨z, hz, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · exact hz.eventually (eventually_lt_of_lt_liminf ha hl)
  · have ht : Tendsto (fun n : ℕ => liminf f F + 1 / ((n : ℝ) + 1)) atTop (𝓝 (liminf f F)) := by
      have h := (tendsto_const_nhds (x := liminf f F)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h
    filter_upwards [ht.eventually_lt_const ha] with n hn using (hzf n).trans hn

/-- The differences `T(a, z) - T(b, z)` are bounded in absolute value by `T(a, b)` (triangle inequality). -/
theorem abs_diff_le (ω : Config) (a b z : ℤ × ℤ) :
    |(passageTime ω a z : ℝ) - passageTime ω b z| ≤ passageTime ω a b := by
  have h1 : (passageTime ω a z : ℝ) ≤ passageTime ω a b + passageTime ω b z := by
    exact_mod_cast Shape.passageTime_triangle ω a b z
  have h2 : (passageTime ω b z : ℝ) ≤ passageTime ω a b + passageTime ω a z := by
    have := Shape.passageTime_triangle ω b a z
    rw [Shape.passageTime_symm ω b a] at this
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

/-- A diagonal extraction: along a sequence of terminals tending to `K` there is a subsequence along which the
differences `T(a, z) - T(b, z)` converge at every pair `(a, b)`; the limit table is an ordinary limit. -/
theorem exists_subseq_isContactLimit (ω : Config) (K : Set Plane) {w : ℕ → ℤ × ℤ}
    (hw : Tendsto w atTop (toContact K)) :
    ∃ (φ : ℕ → ℕ) (Pl : ℤ × ℤ → ℤ × ℤ → ℝ), StrictMono φ ∧ IsContactLimit ω K Pl ∧
      ∀ a b, Tendsto (fun n => (passageTime ω a (w (φ n)) : ℝ) - passageTime ω b (w (φ n))) atTop
        (𝓝 (Pl a b)) := by
  let g : ℕ → (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun n p => (passageTime ω p.1 (w n) : ℝ) - passageTime ω p.2 (w n)
  let S : Set ((ℤ × ℤ) × (ℤ × ℤ) → ℝ) :=
    Set.pi univ fun p => Icc (-(passageTime ω p.1 p.2 : ℝ)) (passageTime ω p.1 p.2)
  have hS : IsCompact S := isCompact_univ_pi fun p => isCompact_Icc
  have hgS : ∀ n, g n ∈ S := fun n p _ => abs_le.1 (abs_diff_le ω p.1 p.2 (w n))
  obtain ⟨P, -, φ, hφ, hlim⟩ := hS.tendsto_subseq hgS
  have hcoord : ∀ a b, Tendsto (fun n => (passageTime ω a (w (φ n)) : ℝ) - passageTime ω b (w (φ n)))
      atTop (𝓝 (P (a, b))) := fun a b => tendsto_pi_nhds.1 hlim (a, b)
  exact ⟨φ, fun a b => P (a, b), hφ, ⟨fun n => w (φ n), hw.comp hφ.tendsto_atTop, hcoord⟩, hcoord⟩

end AhlbergHoffman.Ordinary.ExtremalContactLimitsAux
