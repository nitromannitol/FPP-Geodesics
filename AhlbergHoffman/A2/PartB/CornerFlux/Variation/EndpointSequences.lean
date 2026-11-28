/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Rank
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Selections

/-! # Endpoint approaches inside the all-root selection -/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Prefix density at the origin supplies selected endpoint approaches whose
members really start at the origin, although the whole selection uses all roots. -/
theorem exists_allRoot_endpoint_approaches {ω : Config}
    {Ga Gb : Config → Vertex → Ray} (hin : InwardAt ω Ga Gb) {σ : ℕ → Ray}
    (hσ : ∀ n, Interior Ga Gb ω (σ n 0) (σ n))
    (hdense : ∀ x g, Interior Ga Gb ω x g → ∀ m,
      ∃ n, σ n 0 = x ∧ AgreeUpTo (σ n) g m) :
    ∃ ia ib : ℕ → ℕ,
      (∀ n, Interior Ga Gb ω 0 (σ (ia n))) ∧
      (∀ n, Interior Ga Gb ω 0 (σ (ib n))) ∧
      Tendsto (fun n => σ (ia n)) atTop (𝓝 (Ga ω 0)) ∧
      Tendsto (fun n => σ (ib n)) atTop (𝓝 (Gb ω 0)) := by
  have ha (m : ℕ) : ∃ i, Interior Ga Gb ω 0 (σ i) ∧ AgreeUpTo (σ i) (Ga ω 0) m := by
    obtain ⟨g, hg, ho, hpre⟩ := (hin 0 m).1
    obtain ⟨i, hi, hpi⟩ := hdense 0 g ⟨hg, ho⟩ m
    exact ⟨i, hi ▸ hσ i, fun k hk => (hpi k hk).trans (hpre k hk)⟩
  have hb (m : ℕ) : ∃ i, Interior Ga Gb ω 0 (σ i) ∧ AgreeUpTo (σ i) (Gb ω 0) m := by
    obtain ⟨g, hg, ho, hpre⟩ := (hin 0 m).2
    obtain ⟨i, hi, hpi⟩ := hdense 0 g ⟨hg, ho⟩ m
    exact ⟨i, hi ▸ hσ i, fun k hk => (hpi k hk).trans (hpre k hk)⟩
  choose ia hia hipa using ha
  choose ib hib hipb using hb
  exact ⟨ia, ib, hia, hib, tendsto_of_agreeUpTo hipa, tendsto_of_agreeUpTo hipb⟩

/-- No selected interior end is the first end in the countable cut order. -/
theorem endRank_selected_pos_of_cofinal {ω : Config}
    {Ga Gb : Config → Vertex → Ray} (hin : InwardAt ω Ga Gb)
    (hcofinal : CofinalAt ω Ga Gb) {σ : ℕ → Ray}
    (hσ : ∀ n, Interior Ga Gb ω (σ n 0) (σ n))
    (hdense : ∀ x g, Interior Ga Gb ω x g → ∀ m,
      ∃ n, σ n 0 = x ∧ AgreeUpTo (σ n) g m) (i : ℕ) :
    0 < endRank (Ga ω 0) σ (σ i) := by
  obtain ⟨ia, _, hia, _, hta, _⟩ := exists_allRoot_endpoint_approaches hin hσ hdense
  have hbelow := (hcofinal 0 (fun n => σ (ia n)) hia (σ i) (hσ i).1 (hσ i).2).1 hta
  obtain ⟨n, hn⟩ := hbelow.exists
  exact endRank_pos_of_endsCCW hn

/-- Along those approaches both the order coordinate and all genuine
Busemann coordinates converge to their designated endpoint values. -/
theorem exists_allRoot_endpoint_limits {ω : Config}
    {Ga Gb : Config → Vertex → Ray} (hin : InwardAt ω Ga Gb)
    (hcofinal : CofinalAt ω Ga Gb) (hendpoint : EndpointLimitAt ω Ga Gb)
    (hca : ∀ x y, Coalesce (Ga ω x) (Ga ω y))
    (hcb : ∀ x y, Coalesce (Gb ω x) (Gb ω y)) {σ : ℕ → Ray}
    (hσ : ∀ n, Interior Ga Gb ω (σ n 0) (σ n))
    (hdense : ∀ x g, Interior Ga Gb ω x g → ∀ m,
      ∃ n, σ n 0 = x ∧ AgreeUpTo (σ n) g m)
    {C : ℕ → Cocycle} (hC : ∀ n, IsBusemann ω (σ n) (C n)) {Ba Bb : Cocycle}
    (hBa : IsBusemann ω (Ga ω 0) Ba) (hBb : IsBusemann ω (Gb ω 0) Bb) :
    ∃ ia ib : ℕ → ℕ,
      Tendsto (fun n => endRank (Ga ω 0) σ (σ (ia n))) atTop (𝓝 0) ∧
      Tendsto (fun n => endRank (Ga ω 0) σ (σ (ib n))) atTop (𝓝 2) ∧
      (∀ x y, Tendsto (fun n => C (ia n) x y) atTop (𝓝 (Ba x y))) ∧
      ∀ x y, Tendsto (fun n => C (ib n) x y) atTop (𝓝 (Bb x y)) := by
  obtain ⟨ia, ib, hia, hib, hta, htb⟩ := exists_allRoot_endpoint_approaches hin hσ hdense
  have hleft := (hendpoint 0 (fun n => σ (ia n)) (fun n => C (ia n)) Ba Bb hia
    (fun n => hC (ia n)) hBa hBb).1 hta
  have hright := (hendpoint 0 (fun n => σ (ib n)) (fun n => C (ib n)) Ba Bb hib
    (fun n => hC (ib n)) hBa hBb).2 htb
  refine ⟨ia, ib, ?_, ?_, hleft, hright⟩
  · apply tendsto_endRank_zero
    intro i
    exact ((hcofinal 0 (fun n => σ (ia n)) hia (σ i) (hσ i).1 (hσ i).2).1 hta).mono
      (fun _ hn => hn.not_swap)
  · apply tendsto_endRank_two
    intro i
    filter_upwards [(hcofinal 0 (fun n => σ (ib n)) hib (σ i) (hσ i).1 (hσ i).2).2 htb]
      with n hn
    exact endsCCW_cut_between (interior_global_order hca hcb (hσ i)) (hib n).2 hn

end AhlbergHoffman.A2.PartB.CornerFlux
