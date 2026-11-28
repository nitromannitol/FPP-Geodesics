/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.UniformCoreAux
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.Alternation
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.SkeletonBracket
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeCompact

public section

open Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A convergent sequence of positive violations contradicts the skeleton order. -/
theorem uniformCore_no_sequence (μ : PlaneNorm) (ω : Config) (hω : IsShapeConfig μ ω)
    (hbox : ∀ R η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
      (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
      |(passageTime ω x y : ℝ) - μ.1 (toPlane (y - x))| ≤ η * n)
    (Q : Set (Plane →L[ℝ] ℝ)) (hQ : Q ⊆ extremeSlopes μ)
    (hdense : extremeSlopes μ ⊆ closure Q)
    (hend : ∀ p : Plane, μ.1 p = 1 → (supportSet μ p).Nontrivial →
      (supportSet μ p).extremePoints ℝ ⊆ Q)
    (G : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hGray : ∀ q ∈ Q, ∀ x : ℤ × ℤ, G q x ∈ rays ω x)
    (hGcoal : ∀ q ∈ Q, ∀ x y : ℤ × ℤ, Coalesce (G q x) (G q y))
    (hGlin : ∀ q ∈ Q, ∀ x : ℤ × ℤ, BusemannLinearTo ω (G q x) q)
    (hGuniq : ∀ q ∈ Q, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x,
      BusemannLinearTo ω g q → g = G q x)
    (hGord : ∀ x : ℤ × ℤ, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ q₃ ∈ Q,
      (EndsCCW (G q₁ x) (G q₂ x) (G q₃ x) ↔ SlopeCCW q₁ q₂ q₃))
    (A : ℕ) (ε : ℝ) (hε : 0 < ε) (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (hpos : ∀ k, 0 < N k)
    (x : ℕ → ℤ × ℤ) (g : ℕ → ℕ → ℤ × ℤ)
    (B : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (ρ : ℕ → Plane →L[ℝ] ℝ)
    (y z : ℕ → ℤ × ℤ) (hg : ∀ k, g k ∈ rays ω (x k))
    (hB : ∀ k, IsBusemann ω (g k) (B k))
    (hlin : ∀ k, BusemannLinearTo ω (g k) (ρ k))
    (hext : ∀ k, ρ k ∈ extremeSlopes μ)
    (hy : ∀ k, max |(y k).1| |(y k).2| ≤ (A * N k : ℕ))
    (hz : ∀ k, max |(z k).1| |(z k).2| ≤ (A * N k : ℕ))
    (hbad : ∀ k, ε * N k < B k (y k) (z k) - ρ k (toPlane (z k) - toPlane (y k)))
    (r : Plane →L[ℝ] ℝ) (hr : r ∈ extremeSlopes μ)
    (hρ : Tendsto ρ atTop (𝓝 r)) (v : Plane)
    (hv : Tendsto (fun k => (N k : ℝ)⁻¹ • (toPlane (z k) - toPlane (y k))) atTop (𝓝 v)) :
    False := by
  classical
  let w := fun k => (N k : ℝ)⁻¹ • (toPlane (z k) - toPlane (y k))
  have hn (k) : (0 : ℝ) < N k := by exact_mod_cast hpos k
  have hval : Tendsto (fun k => ρ k (w k)) atTop (𝓝 (r v)) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto (r, v)).comp (hρ.prodMk_nhds hv)
  have hμval : Tendsto (fun k => μ.1 (w k)) atTop (𝓝 (μ.1 v)) :=
    (Convex.continuous_seminorm μ.1).tendsto v |>.comp hv
  have hbad' (k) : ρ k (w k) + ε < B k (y k) (z k) / N k := by
    dsimp [w]
    simp only [map_smul, smul_eq_mul]
    apply (lt_div_iff₀ (hn k)).2
    have := hbad k
    field_simp [(hn k).ne']
    nlinarith only [this]
  -- Domination and the box estimate preserve the positive gap in the limit.
  have hμbound : r v + ε ≤ μ.1 v := by
    apply le_of_forall_pos_le_add
    intro η hη
    suffices hh : r v + ε - μ.1 v ≤ η by linarith only [hh]
    apply le_of_tendsto ((hval.add_const ε).sub hμval) ?_
    filter_upwards [hN.eventually (hbox A η hη)] with k hk
    have hcoord (a : ℤ × ℤ) (ha : max |a.1| |a.2| ≤ (A * N k : ℕ)) :
        |(a.1 : ℝ)| ≤ (A : ℝ) * N k ∧ |(a.2 : ℝ)| ≤ (A : ℝ) * N k := by
      constructor
      · exact_mod_cast (le_max_left |a.1| |a.2|).trans ha
      · exact_mod_cast (le_max_right |a.1| |a.2|).trans ha
    have ht := (abs_le.1 (hk (y k) (z k) (hcoord _ (hy k)) (hcoord _ (hz k)))).2
    have hd := (le_abs_self (B k (y k) (z k))).trans (R418.isBusemann_abs_le (hB k) _ _)
    have hm : μ.1 (w k) = μ.1 (toPlane (z k) - toPlane (y k)) / N k := by
      simp only [w, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos (hn k), div_eq_mul_inv]
      ring
    rw [R418.toPlane_sub] at ht
    rw [hm]
    have hb := hbad' k
    have ht' : B k (y k) (z k) / N k ≤
        μ.1 (toPlane (z k) - toPlane (y k)) / N k + η := by
      apply (div_le_iff₀ (hn k)).2
      field_simp [(hn k).ne']
      linarith only [ht, hd]
    linarith only [hb, ht']
  -- A fixed skeleton slope has one common field, so it cannot keep violating the bound.
  have hne : ∀ᶠ k in atTop, ρ k = r → r ∉ Q := by
    by_cases hrQ : r ∈ Q
    · obtain ⟨Br, hBr, hrlin⟩ := hGlin r hrQ 0
      filter_upwards [hN.eventually (uniformCore_box hBr hrlin A (half_pos hε))] with k hk heq
      intro _
      have hgeq := hGuniq r hrQ (x k) (g k) (hg k) (heq ▸ hlin k)
      have hBeq : B k = Br := R418.isBusemann_unique (hB k)
        (hgeq ▸ R418.IsBusemann.of_coalesce hBr (hGcoal r hrQ 0 (x k)))
      have hb := hbad k
      rw [heq, hBeq] at hb
      have hh := (le_abs_self _).trans (hk _ _ (hy k) (hz k))
      have hp := hn k
      nlinarith only [hb, hh, hp, hε]
    · exact Eventually.of_forall fun _ _ => hrQ
  -- Discard those equalities and bracket the remaining slopes along a subsequence.
  obtain ⟨ψ, hψ, hψne⟩ := extraction_of_eventually_atTop hne
  let s := r v + ε / 2
  have hrs : r v < s := by dsimp [s]; linarith
  have hsμ : s < μ.1 v := by dsimp [s]; linarith only [hμbound, hε]
  obtain ⟨φ, qa, qb, qc, hφ, hqa, hqb, hqc, ha, hb, hc, habc, hbetween⟩ :=
    exists_bracket_in_skeleton μ Q hQ hdense hend (ρ ∘ ψ) r
      (fun k => hext (ψ k)) hr (hρ.comp hψ.tendsto_atTop) hψne v s hrs hsμ
  obtain ⟨Ba, hBa, hla⟩ := hGlin qa hqa 0
  obtain ⟨Bb, hBb, hlb⟩ := hGlin qb hqb 0
  obtain ⟨Bc, hBc, hlc⟩ := hGlin qc hqc 0
  have hla' := uniformCore_limit hBa hla A N hN hpos y z hy hz v hv
  have hlb' := uniformCore_limit hBb hlb A N hN hpos y z hy hz v hv
  have hlc' := uniformCore_limit hBc hlc A N hN hpos y z hy hz v hv
  have hhigh : ∀ᶠ k in atTop, s < B k (y k) (z k) / N k := by
    filter_upwards [hval.eventually (lt_mem_nhds (show s - ε < r v by dsimp [s]; linarith))] with k hk
    linarith only [hk, hbad' k]
  -- The three fixed fields and the violating field alternate across the same level.
  have hev := (((hla'.eventually (gt_mem_nhds ha)).and (hlb'.eventually (gt_mem_nhds hb))).and
    ((hlc'.eventually (lt_mem_nhds hc)).and hhigh))
  obtain ⟨j, ⟨hja, hjb⟩, hjc, hjg⟩ :=
    ((hψ.tendsto_atTop.comp hφ.tendsto_atTop).eventually hev).exists
  let k := ψ (φ j)
  have hroot (q) (hq : q ∈ Q) : G q (x k) ∈ rays ω (G q (x k) 0) := by
    simpa only [(hGray q hq (x k)).1] using hGray q hq (x k)
  have hgroot : g k ∈ rays ω (g k 0) := by simpa only [(hg k).1] using hg k
  apply not_alternating_of_slopeCCW μ ω hω (G qa (x k)) (g k) (G qb (x k)) (G qc (x k))
    qa (ρ k) qb qc (hroot qa hqa) hgroot (hroot qb hqb) (hroot qc hqc)
    (hQ hqa) (hext k) (hQ hqb) (hQ hqc)
    (hGlin qa hqa (x k)) (hlin k) (hGlin qb hqb (x k)) (hGlin qc hqc (x k))
    (hbetween j) habc (hGord (x k) qa hqa qb hqb qc hqc)
    Ba (B k) Bb Bc (R418.IsBusemann.of_coalesce hBa (hGcoal qa hqa 0 (x k))) (hB k)
    (R418.IsBusemann.of_coalesce hBb (hGcoal qb hqb 0 (x k)))
    (R418.IsBusemann.of_coalesce hBc (hGcoal qc hqc 0 (x k))) (y k) (z k) (s * N k)
  exact ⟨(div_lt_iff₀ (hn k)).1 hja, (lt_div_iff₀ (hn k)).1 hjg,
    (div_lt_iff₀ (hn k)).1 hjb, (lt_div_iff₀ (hn k)).1 hjc⟩

end AhlbergHoffman.A2.Prescribed
