/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.CoalescingArms
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.RetainedSitesAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.RetainedSitesAuxGeometry

/-!
# Arms of the occupied sites of one direction

Among any three arms of the selected lines through occupied row sites with one single direction `u` and
forms with contact arc `{u}`, two coalesce (this is the exclusion of three ends in one group, in the
form `hthree`), and an unbounded set of occupied row sites of one direction, not parallel to the row, is
impossible (Part IV, Section 6).
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Among three arms with one single direction two coalesce.** -/
theorem retainedSites_two_coalesce (μ : PlaneNorm) (ω : Config)
    (Q : ℤ × ℤ → ℤ → ℤ × ℤ)
    (hthree : ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => Q (o i) (s i * k)) (fun k : ℕ => Q (o j) (s j * k))) →
      ¬ ((∃ u : Plane, (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial ∧
            ∀ i, dir (fun k : ℕ => Q (o i) (s i * k)) = {u}) ∨
         ∃ r : Plane →L[ℝ] ℝ, ∀ i, BusemannLinearTo ω (fun k : ℕ => Q (o i) (s i * k)) r ∧
            ∃ v ∈ dir (fun k : ℕ => Q (o i) (s i * k)), ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial))
    (τ : ℤ × ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (u : Plane) (S : Set ℤ)
    (hocc : ∀ j ∈ S, IsOccupied ω (j • τ))
    (hdir : ∀ j ∈ S, dir (fun k : ℕ => Q (j • τ) (s * k)) = {u})
    (hlin : ∀ j ∈ S, ∃ r : Plane →L[ℝ] ℝ, contactArc μ r = {u} ∧
      BusemannLinearTo ω (fun k : ℕ => Q (j • τ) (s * k)) r)
    (a b c : ℤ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    Coalesce (fun k : ℕ => Q (a • τ) (s * k)) (fun k : ℕ => Q (b • τ) (s * k)) ∨
    Coalesce (fun k : ℕ => Q (a • τ) (s * k)) (fun k : ℕ => Q (c • τ) (s * k)) ∨
    Coalesce (fun k : ℕ => Q (b • τ) (s * k)) (fun k : ℕ => Q (c • τ) (s * k)) := by
  classical
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨hab, hac, hbc⟩ := hcon
  let jj : Fin 3 → ℤ := ![a, b, c]
  have hjj : ∀ i, jj i ∈ S := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hnc : ∀ i i', i ≠ i' → ¬ Coalesce (fun k : ℕ => Q ((fun i => jj i • τ) i) ((fun _ => s) i * k))
      (fun k : ℕ => Q ((fun i => jj i • τ) i') ((fun _ => s) i' * k)) := by
    intro i i' hii'
    fin_cases i <;> fin_cases i'
    · exact absurd rfl hii'
    · exact hab
    · exact hac
    · exact fun h => hab (retainedSites_coalesce_symm h)
    · exact absurd rfl hii'
    · exact hbc
    · exact fun h => hac (retainedSites_coalesce_symm h)
    · exact fun h => hbc (retainedSites_coalesce_symm h)
    · exact absurd rfl hii'
  refine hthree (fun i => jj i • τ) (fun _ => s) (fun i => hocc _ (hjj i)) (fun _ => hs) hnc ?_
  by_cases hcor : (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial
  · exact Or.inl ⟨u, hcor, fun i => hdir _ (hjj i)⟩
  · right
    have hsub := Set.not_nontrivial_iff.1 hcor
    choose! r hr using hlin
    have hrmem : ∀ j ∈ S, r j ∈ supportSet μ ((μ.1 u)⁻¹ • u) := fun j hj =>
      retainedSites_mem_supportSet μ (r j) u (hr j hj).1
    refine ⟨r a, fun i => ⟨?_, u, by rw [hdir _ (hjj i)]; rfl, hcor⟩⟩
    have h : r (jj i) = r a := hsub (hrmem _ (hjj i)) (hrmem a ha)
    rw [← h]
    exact (hr _ (hjj i)).2

/-- **The occupied row sites of one direction, not parallel to the row, are bounded above.** -/
theorem retainedSites_bddAbove (μ : PlaneNorm) (ω : Config) (hmet : IsMetricConfig ω)
    (Q : ℤ × ℤ → ℤ → ℤ × ℤ)
    (hql : ∀ o, IsOccupied ω o → Q o 0 = o ∧ Function.Injective (Q o) ∧ IsBigeodesic ω (Q o))
    (hthree : ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => Q (o i) (s i * k)) (fun k : ℕ => Q (o j) (s j * k))) →
      ¬ ((∃ u : Plane, (supportSet μ ((μ.1 u)⁻¹ • u)).Nontrivial ∧
            ∀ i, dir (fun k : ℕ => Q (o i) (s i * k)) = {u}) ∨
         ∃ r : Plane →L[ℝ] ℝ, ∀ i, BusemannLinearTo ω (fun k : ℕ => Q (o i) (s i * k)) r ∧
            ∃ v ∈ dir (fun k : ℕ => Q (o i) (s i * k)), ¬ (supportSet μ ((μ.1 v)⁻¹ • v)).Nontrivial))
    (d : ℤ × ℤ → Plane)
    (hd : ∀ z : ℤ × ℤ, IsOccupied ω z → ∃ r₁ r₂ : Plane →L[ℝ] ℝ,
        dir (fun k : ℕ => Q z k) = {d z} ∧ dir (fun k : ℕ => Q z (-(k : ℤ))) = {-(d z)} ∧
        contactArc μ r₁ = {d z} ∧ contactArc μ r₂ = {-(d z)} ∧
        BusemannLinearTo ω (fun k : ℕ => Q z k) r₁ ∧
        BusemannLinearTo ω (fun k : ℕ => Q z (-(k : ℤ))) r₂)
    (τ : ℤ × ℤ) (v : Plane) (hτ : ¬ ∃ c : ℝ, toPlane τ = c • v) (S : Set ℤ)
    (hS : ∀ j ∈ S, IsOccupied ω (j • τ) ∧ d (j • τ) = v) : BddAbove S := by
  classical
  by_contra hbdd
  rw [not_bddAbove_iff] at hbdd
  have hτ0 : toPlane τ ≠ 0 := fun h => hτ ⟨0, by rw [h, zero_smul]⟩
  have hocc : ∀ j ∈ S, IsOccupied ω (j • τ) := fun j hj => (hS j hj).1
  -- forward arms
  have hdir₁ : ∀ j ∈ S, dir (fun k : ℕ => Q (j • τ) (1 * k)) = {v} := by
    intro j hj
    obtain ⟨r₁, r₂, h1, -⟩ := hd _ (hS j hj).1
    rw [(hS j hj).2] at h1
    simpa only [one_mul] using h1
  have hlin₁ : ∀ j ∈ S, ∃ r : Plane →L[ℝ] ℝ, contactArc μ r = {v} ∧
      BusemannLinearTo ω (fun k : ℕ => Q (j • τ) (1 * k)) r := by
    intro j hj
    obtain ⟨r₁, r₂, -, -, h3, -, h5, -⟩ := hd _ (hS j hj).1
    rw [(hS j hj).2] at h3
    exact ⟨r₁, h3, by simpa only [one_mul] using h5⟩
  -- backward arms
  have hdir₂ : ∀ j ∈ S, dir (fun k : ℕ => Q (j • τ) (-1 * k)) = {-v} := by
    intro j hj
    obtain ⟨r₁, r₂, -, h2, -⟩ := hd _ (hS j hj).1
    rw [(hS j hj).2] at h2
    simpa only [neg_one_mul] using h2
  have hlin₂ : ∀ j ∈ S, ∃ r : Plane →L[ℝ] ℝ, contactArc μ r = {-v} ∧
      BusemannLinearTo ω (fun k : ℕ => Q (j • τ) (-1 * k)) r := by
    intro j hj
    obtain ⟨r₁, r₂, -, -, -, h4, -, h6⟩ := hd _ (hS j hj).1
    rw [(hS j hj).2] at h4
    exact ⟨r₂, h4, by simpa only [neg_one_mul] using h6⟩
  -- two classes of forward arms and of backward arms
  have hcl₁ := retainedSites_two_classes S
    (fun a b => Coalesce (fun k : ℕ => Q (a • τ) (1 * k)) (fun k : ℕ => Q (b • τ) (1 * k)))
    (fun x _ y _ h => retainedSites_coalesce_symm h)
    (fun x _ y _ z _ h h' => retainedSites_coalesce_trans h h')
    (fun a ha b hb c hc => retainedSites_two_coalesce μ ω Q hthree τ 1 (Or.inl rfl) v S hocc hdir₁ hlin₁
      a b c ha hb hc)
  have hcl₂ := retainedSites_two_classes S
    (fun a b => Coalesce (fun k : ℕ => Q (a • τ) (-1 * k)) (fun k : ℕ => Q (b • τ) (-1 * k)))
    (fun x _ y _ h => retainedSites_coalesce_symm h)
    (fun x _ y _ z _ h h' => retainedSites_coalesce_trans h h')
    (fun a ha b hb c hc => retainedSites_two_coalesce μ ω Q hthree τ (-1) (Or.inr rfl) (-v) S hocc hdir₂
      hlin₂ a b c ha hb hc)
  obtain ⟨j₀, hj₀, hcl⟩ := retainedSites_exists_class S hbdd _ _ hcl₁ hcl₂
  obtain ⟨hq0, hinj0, hbi0⟩ := hql _ (hocc j₀ hj₀)
  -- every site of the class lies on the line through `j₀ τ`
  have hrange : ∀ j ∈ {j | j ∈ S ∧ Coalesce (fun k : ℕ => Q (j₀ • τ) (1 * k)) (fun k : ℕ => Q (j • τ) (1 * k)) ∧
      Coalesce (fun k : ℕ => Q (j₀ • τ) (-1 * k)) (fun k : ℕ => Q (j • τ) (-1 * k))},
      j • τ ∈ Set.range (Q (j₀ • τ)) := by
    rintro j ⟨hjS, hf, hb⟩
    obtain ⟨hqj, -, hbij⟩ := hql _ (hocc j hjS)
    have hrg := range_eq_of_coalescing_arms ω hmet (Q (j₀ • τ)) (Q (j • τ)) hbi0 hbij
      (by simpa only [one_mul] using hf) (by simpa only [neg_one_mul] using hb)
    rw [hrg]
    exact ⟨0, hqj⟩
  have hunb : ∀ N : ℤ, ∃ j ∈ {j | j ∈ S ∧
      Coalesce (fun k : ℕ => Q (j₀ • τ) (1 * k)) (fun k : ℕ => Q (j • τ) (1 * k)) ∧
      Coalesce (fun k : ℕ => Q (j₀ • τ) (-1 * k)) (fun k : ℕ => Q (j • τ) (-1 * k))}, N < j := by
    intro N
    obtain ⟨j, hjS, hjN, h1, h2⟩ := hcl N
    exact ⟨j, ⟨hjS, h1, h2⟩, hjN⟩
  have hrec := retainedSites_recur_of_range (Q (j₀ • τ)) τ hτ0 _ hunb hrange
  have hw1 : ‖unitDir τ‖ = 1 := retainedSites_norm_unitDir hτ0
  have hτw : toPlane τ = ‖toPlane τ‖ • unitDir τ := by
    unfold unitDir
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hτ0)]
  obtain ⟨r₁, r₂, hf, hb, -⟩ := hd _ (hocc j₀ hj₀)
  rw [(hS j₀ hj₀).2] at hf hb
  rcases hrec with hrec | hrec
  · have hmem : unitDir τ ∈ dir (fun k : ℕ => Q (j₀ • τ) k) := by
      refine ⟨hw1, ?_⟩
      rw [mapClusterPt_iff_frequently]
      intro s hs
      exact hrec.mono fun k hk => by rw [hk]; exact mem_of_mem_nhds hs
    rw [hf] at hmem
    have hmem' : unitDir τ = v := hmem
    exact hτ ⟨‖toPlane τ‖, by rw [← hmem']; exact hτw⟩
  · have hmem : unitDir τ ∈ dir (fun k : ℕ => Q (j₀ • τ) (-(k : ℤ))) := by
      refine ⟨hw1, ?_⟩
      rw [mapClusterPt_iff_frequently]
      intro s hs
      exact hrec.mono fun k hk => by rw [hk]; exact mem_of_mem_nhds hs
    rw [hb] at hmem
    have hmem' : unitDir τ = -v := hmem
    exact hτ ⟨-‖toPlane τ‖, by rw [neg_smul, ← smul_neg, ← hmem']; exact hτw⟩

end AhlbergHoffman.A2.EndBoundary
