/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionClassSelectAux

/-!
# Borel selection of the lexicographically least member of a fusion class

Successive coordinates: at each depth the least-coded vertex keeping the class nonempty (nonemptiness
being Borel by the Borel nonemptiness test); the limit of the greedy prefixes is the lexicographically least member.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace AhlbergHoffman.A2.PartD

/-- The selected path. -/
noncomputable def fcSel (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (ω : Config)
    (k : ℕ) : ℤ × ℤ :=
  if k = 0 then v else (fcStage v Q C k ω).getD (k - 1) v

theorem fcStage_length (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (ω : Config) (n : ℕ) :
    (fcStage v Q C n ω).length = Q.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fcStage, ih]; omega

theorem fcStage_prefix (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (ω : Config)
    {m n : ℕ} (h : m ≤ n) : fcStage v Q C m ω <+: fcStage v Q C n ω := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (List.prefix_append _ _)

theorem fcSel_eq_stage (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (ω : Config)
    (n i : ℕ) (hi : i < (fcStage v Q C n ω).length) :
    fcSel v Q C ω (i + 1) = (fcStage v Q C n ω)[i] := by
  have hia : i < (fcStage v Q C (i + 1) ω).length := by rw [fcStage_length]; omega
  have h1 : fcSel v Q C ω (i + 1) = (fcStage v Q C (i + 1) ω)[i] := by
    simp [fcSel, List.getElem?_eq_getElem hia]
  rw [h1]
  rcases le_total n (i + 1) with h | h
  · exact ((fcStage_prefix v Q C ω h).getElem hi).symm
  · exact (fcStage_prefix v Q C ω h).getElem hia

theorem measurable_fcSel (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (k : ℕ) :
    Measurable fun ω => fcSel v Q C ω k := by
  refine measurable_to_countable' fun z => ?_
  by_cases hk : k = 0
  · simp only [fcSel, hk, ite_true]
    exact MeasurableSet.const _
  · have : (fun ω => fcSel v Q C ω k) ⁻¹' {z} = ⋃ L : List (ℤ × ℤ),
        {ω : Config | fcStage v Q C k ω = L} ∩ {_ω : Config | L.getD (k - 1) v = z} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq, fcSel,
        hk, ite_false]
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨L, rfl, h⟩; exact h
    rw [this]
    exact MeasurableSet.iUnion fun L =>
      (measurableSet_fcStage_eq v Q C k L).inter (MeasurableSet.const _)

theorem fusionClass_extend {ω : Config} {v : ℤ × ℤ} {L : List (ℤ × ℤ)} {C : List Connector}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ fusionClass ω v L C) :
    g ∈ fusionClass ω v (L ++ [g (L.length + 1)]) C := by
  refine ⟨⟨hg.1.1, fun i hi => ?_⟩, hg.2⟩
  by_cases h : i < L.length
  · rw [List.getElem_append_left h]; exact hg.1.2 i h
  · have : i = L.length := by simp at hi; omega
    subst this
    simp

theorem fcStage_nonempty (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (ω : Config)
    (hne : (fusionClass ω v Q C).Nonempty) :
    ∀ n, (fusionClass ω v (fcStage v Q C n ω) C).Nonempty := by
  intro n
  induction n with
  | zero => exact hne
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    have hex : ∃ y, (fusionClass ω v (fcStage v Q C n ω ++ [y]) C).Nonempty :=
      ⟨_, g, fusionClass_extend hg⟩
    exact (fcMin_spec hex).1

theorem fcSel_agree (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (ω : Config) (n : ℕ)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ fusionClass ω v (fcStage v Q C n ω) C) :
    ∀ i ≤ Q.length + n, g i = fcSel v Q C ω i := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [fcSel, hg.1.1.1]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < (fcStage v Q C n ω).length := by rw [fcStage_length]; omega
    rw [hg.1.2 j hj, fcSel_eq_stage v Q C ω n j hj]

theorem fcSel_mem (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (ω : Config)
    (hne : (fusionClass ω v Q C).Nonempty) : fcSel v Q C ω ∈ fusionClass ω v Q C := by
  have H := fcStage_nonempty v Q C ω hne
  choose gs hgs using H
  have hconv : Tendsto gs atTop (nhds (fcSel v Q C ω)) := by
    refine tendsto_pi_nhds.2 fun k => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (fcSel_agree v Q C ω n (hgs n) k (by omega)).symm
  refine (fusionClass_isClosed ω v Q C).mem_of_tendsto hconv (Eventually.of_forall fun n => ?_)
  -- every `gs n` lies in the class of the prefix `Q`
  obtain ⟨⟨hr, hc⟩, hC⟩ := hgs n
  refine ⟨⟨hr, fun i hi => ?_⟩, hC⟩
  have hpre := fcStage_prefix v Q C ω (Nat.zero_le n)
  have := hc i (by rw [fcStage_length]; omega)
  rw [this]
  exact (hpre.getElem (show i < Q.length from hi)).symm

theorem fcSel_lexLE (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (ω : Config)
    {g : ℕ → ℤ × ℤ} (hg : g ∈ fusionClass ω v Q C) : LexLE (fcSel v Q C ω) g := by
  classical
  by_cases heq : fcSel v Q C ω = g
  · exact Or.inl heq
  right
  have hex : ∃ k, fcSel v Q C ω k ≠ g k := by
    by_contra h; push Not at h; exact heq (funext h)
  let k₀ := Nat.find hex
  have hk₀ : fcSel v Q C ω k₀ ≠ g k₀ := Nat.find_spec hex
  have hlt : ∀ i < k₀, fcSel v Q C ω i = g i := fun i hi => by
    have := Nat.find_min hex hi; push Not at this; exact this
  have hk0 : k₀ ≠ 0 := by
    intro h0
    apply hk₀
    rw [h0]
    simp [fcSel, hg.1.1.1]
  obtain ⟨j, hj⟩ : ∃ j, k₀ = j + 1 := ⟨k₀ - 1, by omega⟩
  have hjQ : Q.length ≤ j := by
    by_contra hcon
    push Not at hcon
    apply hk₀
    rw [hj, hg.1.2 j hcon]
    have := fcSel_eq_stage v Q C ω 0 j hcon
    exact this
  obtain ⟨n, hn⟩ : ∃ n, j = Q.length + n := ⟨j - Q.length, by omega⟩
  -- the class with the greedy prefix of length `n` contains `g`
  have hgn : g ∈ fusionClass ω v (fcStage v Q C n ω) C := by
    refine ⟨⟨hg.1.1, fun i hi => ?_⟩, hg.2⟩
    rw [fcStage_length] at hi
    rw [← fcSel_eq_stage v Q C ω n i (by rw [fcStage_length]; omega)]
    exact (hlt (i + 1) (by omega)).symm
  have hex' : ∃ y, (fusionClass ω v (fcStage v Q C n ω ++ [y]) C).Nonempty :=
    ⟨_, g, fusionClass_extend hgn⟩
  have hlen : (fcStage v Q C n ω).length = j := by rw [fcStage_length]; omega
  have hmin := (fcMin_spec hex').2 (g (j + 1)) (by
    have := fusionClass_extend hgn
    rw [hlen] at this
    exact ⟨g, this⟩)
  have hsel : fcSel v Q C ω (j + 1) = fcLeast ω v C (fcStage v Q C n ω) := by
    have := fcSel_eq_stage v Q C ω (n + 1) j (by simp [fcStage_length]; omega)
    rw [this]
    simp [fcStage, hlen]
  refine ⟨k₀, hlt, ?_⟩
  have hne : Encodable.encode (fcSel v Q C ω k₀) ≠ Encodable.encode (g k₀) :=
    fun e => hk₀ (Encodable.encode_injective e)
  rw [hj] at hne ⊢
  rw [hsel] at hne ⊢
  have : Encodable.encode (fcLeast ω v C (fcStage v Q C n ω)) ≤ Encodable.encode (g (j + 1)) := hmin
  omega

/-- **Borel selection of the lexicographically least member**: there is a Borel selection `sel ω` of the
lexicographically least member of the class whenever it is nonempty. Proof: successive coordinates, the least
extendible code at each depth (extendibility is the Borel nonemptiness test for the longer cylinder with the same
connectors), limit of measurable coordinates. Uses compactness of the class and the Borel nonemptiness test. -/
theorem exists_borel_lexLeast_fusionClass_proof (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    ∃ sel : Config → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => sel ω k) ∧
      ∀ ω, (fusionClass ω v Q C).Nonempty →
        sel ω ∈ fusionClass ω v Q C ∧ ∀ g ∈ fusionClass ω v Q C, LexLE (sel ω) g :=
  ⟨fcSel v Q C, measurable_fcSel v Q C, fun ω hne =>
    ⟨fcSel_mem v Q C ω hne, fun _ hg => fcSel_lexLE v Q C ω hg⟩⟩

end AhlbergHoffman.A2.PartD
