/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.ExcB.CoverCore
public import AhlbergHoffman.Bigeo.Part1.ExcB.Approx
public import AhlbergHoffman.Bigeo.Part1.Obligations.Busemann
public import AhlbergHoffman.Bigeo.Part1.Obligations.Charts

/-!
# Countable measurable cover of the labels with non-unique Busemann function

The labels with non-unique Busemann function, in the countable cover of the exceptional labels. Uses the
canonical tree, confinement events and Busemann monotonicity (`BuseMonoAux`).
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

theorem exists_busemannJump_cover (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∃ σ : ℕ → Config → Plane →L[ℝ] ℝ, (∀ m, Measurable (σ m)) ∧ (∀ m ω, σ m ω ∈ J.arc) ∧
      ∀ᵐ ω ∂P, ∀ ρ ∈ J.arc, (∃ x y : ℤ × ℤ, ∃ g ∈ rays ω x, ∃ h ∈ rays ω y,
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ ∧
          ∃ Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g Bg ∧ IsBusemann ω h Bh ∧ Bg ≠ Bh) →
        ρ ∈ Set.range fun m => σ m ω := by
  classical
  obtain ⟨DJ⟩ := nonempty_chartPartition J
  have hDc : DJ.all.Countable := DJ.all_countable
  have hDarc : DJ.all ⊆ J.arc := DJ.all_subset_arc
  have hρlD : J.ρl ∈ DJ.all := Set.mem_iUnion.2 ⟨0, by exact_mod_cast DJ.ends.1⟩
  have hdense : J.arc ⊆ closure DJ.all := DJ.dense
  have hcan : ∀ γ : Plane →L[ℝ] ℝ, ∃ (Ω : Set Config) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
      IsSupporting μ γ → IsCanonicalTree P μ γ Ω G := by
    intro γ
    by_cases h : IsSupporting μ γ
    · obtain ⟨Ω, G, hG⟩ := canonical_family P hP μ hμ γ h
      exact ⟨Ω, G, fun _ => hG⟩
    · exact ⟨∅, fun _ x _ => x, fun h' => absurd h' h⟩
  choose Ωc Gc hc using hcan
  have hDsupp : ∀ γ ∈ DJ.all, IsCanonicalTree P μ γ (Ωc γ) (Gc γ) := fun γ hγ =>
    hc γ (J.isSupporting_of_mem_arc (hDarc hγ))
  have hsl := J.isSupporting_of_mem_arc J.ρl_mem_arc
  have hsr := J.isSupporting_of_mem_arc J.ρr_mem_arc
  have hl := hc J.ρl hsl
  have hr := hc J.ρr hsr
  have hnl := hc (-J.ρl) (isSupporting_neg hsl)
  have hnr := hc (-J.ρr) (isSupporting_neg hsr)
  have hGD : ∀ γ ∈ DJ.all, ∀ x n, Measurable fun ω => Gc γ ω x n := fun γ hγ =>
    (hDsupp γ hγ).2.2.2.1
  have : Countable DJ.all := hDc.to_subtype
  have : Nonempty (((ℤ × ℤ) × (ℤ × ℤ) × ℕ × ℕ × ℚ) ⊕ DJ.all) := ⟨Sum.inr ⟨J.ρl, hρlD⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (((ℤ × ℤ) × (ℤ × ℤ) × ℕ × ℕ × ℚ) ⊕ DJ.all)
  let sig : (((ℤ × ℤ) × (ℤ × ℤ) × ℕ × ℕ × ℚ) ⊕ DJ.all) → Config → Plane →L[ℝ] ℝ :=
    Sum.elim (fun t => excMap J DJ.all Gc (Gc J.ρl) (Gc J.ρr) (Gc (-J.ρl)) (Gc (-J.ρr))
      t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) (fun γ _ => (γ : Plane →L[ℝ] ℝ))
  refine ⟨fun m => sig (f m), fun m => ?_, fun m ω => ?_, ?_⟩
  · show Measurable (sig (f m))
    generalize f m = i
    rcases i with t | γ
    · exact measurable_excMap J hDc hGD hl.2.2.2.1 hr.2.2.2.1 hnl.2.2.2.1 hnr.2.2.2.1
        t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
    · exact measurable_const
  · show sig (f m) ω ∈ J.arc
    generalize f m = i
    rcases i with t | γ
    · exact excMap_mem_arc J DJ.all Gc (Gc J.ρl) (Gc J.ρr) (Gc (-J.ρl)) (Gc (-J.ρr))
        t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ω
    · exact hDarc γ.2
  have hDae : ∀ᵐ ω ∂P, ∀ γ ∈ DJ.all, ω ∈ Ωc γ :=
    (MeasureTheory.ae_ball_iff hDc).2 fun γ hγ =>
      (mem_ae_iff_prob_eq_one (hDsupp γ hγ).1).2 (hDsupp γ hγ).2.1
  filter_upwards [ae_monoAt P hP μ hμ D₀ J, ae_confined_sublinear P hP μ hμ D₀ J,
    ae_mem_confEvent_iff P hP μ hμ D₀ J hl hr hnl hnr, hDae] with ω hmono hconf hequiv hΩ
  obtain ⟨hfin, hsub⟩ := hconf
  rintro ρ hρ ⟨x0, y0, g, hg, h, hh, hgl, hhl, Bg, Bh, hBg, hBh, hne⟩
  by_cases hρD : ρ ∈ DJ.all
  · obtain ⟨m, hm⟩ := hf (Sum.inr ⟨ρ, hρD⟩)
    exact ⟨m, by simp [sig, hm]⟩
  have hlt : J.r J.ρl < J.r ρ := by
    refine lt_of_le_of_ne hρ.2.1 fun hh' => hρD ?_
    have := injOn_r_upperDual μ J.F J.ρl_upper hρ.1 hh'
    exact this ▸ hρlD
  have happrox := fun ε hε => exists_mem_dense_between P hP μ hμ J hdense hρ hlt ε hε
  have hcanω : ∀ γ ∈ DJ.all, Gc γ ω 0 ∈ rays ω 0 ∧ BusemannLinearTo ω (Gc γ ω 0) γ := fun γ hγ => by
    have := ((hDsupp γ hγ).2.2.2.2.2 ω (hΩ γ hγ)).1 0
    exact ⟨this.1, this.2.1⟩
  obtain ⟨a, b, hab⟩ : ∃ a b, Bg a b ≠ Bh a b := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun a => funext fun b => hcon a b)
  obtain ⟨Ha, hHa⟩ := hfin a
  obtain ⟨Hb, hHb⟩ := hfin b
  obtain ⟨n, l, hz, hsa, hsb⟩ := exists_site J hsub a b Ha Hb
  have key : ∀ (w : ℤ × ℤ) (k : ℕ), Confined J ω w ((k : ℝ) + 1) → SepCond J w (J.site n) k l →
      Bg w (J.site n) ≠ Bh w (J.site n) → ∃ m, sig (f m) ω = ρ := by
    intro w k hw hs hne'
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    have hl1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) l; linarith
    have hx := (hequiv w _ hk).2 hw
    have hy := (hequiv (J.site n) _ hl1).2 hz
    have finish : ∀ q : ℚ, tval J DJ.all Gc w (J.site n) q ω = J.r ρ → ∃ m, sig (f m) ω = ρ := by
      intro q hq
      obtain ⟨m, hm⟩ := hf (Sum.inl (w, J.site n, k, l, q))
      refine ⟨m, ?_⟩
      have e : sig (f m) ω = excMap J DJ.all Gc (Gc J.ρl) (Gc J.ρr) (Gc (-J.ρl)) (Gc (-J.ρr))
          w (J.site n) k l q ω := by rw [hm]; rfl
      rw [e, excMap_eq J DJ.all Gc (Gc J.ρl) (Gc J.ρr) (Gc (-J.ρl)) (Gc (-J.ρr)) w (J.site n) k l q ω
        hs hx hy, hq, rinvArc_r J hρ]
    rcases lt_or_gt_of_ne hne' with hlt' | hgt
    · obtain ⟨q, hq⟩ := exists_rat_tval_eq J hDarc hρlD Gc hmono hcanω hs hw hz hρ hρD hg hh hgl hhl
        hBg hBh hlt' happrox
      exact finish q hq
    · obtain ⟨q, hq⟩ := exists_rat_tval_eq J hDarc hρlD Gc hmono hcanω hs hw hz hρ hρD hh hg hhl hgl
        hBh hBg hgt happrox
      exact finish q hq
  have hself : ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, ∀ {g' : ℕ → ℤ × ℤ}, IsBusemann ω g' B → ∀ x, B x x = 0 := by
    intro B g' hB x
    have := R418.isBusemann_add hB x x x
    linarith
  have cocycle : ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, ∀ {g' : ℕ → ℤ × ℤ}, IsBusemann ω g' B →
      B a b = B a (J.site n) - B b (J.site n) := by
    intro B g' hB
    have e1 := R418.isBusemann_add hB a (J.site n) b
    have e2 := R418.isBusemann_add hB b (J.site n) b
    have e3 := hself B hB b
    linarith
  have hCa : Confined J ω a ((Ha : ℝ) + 1) := hHa.mono (by linarith)
  have hCb : Confined J ω b ((Hb : ℝ) + 1) := hHb.mono (by linarith)
  by_cases hA : Bg a (J.site n) = Bh a (J.site n)
  · have hB : Bg b (J.site n) ≠ Bh b (J.site n) := by
      intro hB
      apply hab
      rw [cocycle Bg hBg, cocycle Bh hBh, hA, hB]
    obtain ⟨m, hm⟩ := key b Hb hCb hsb hB
    exact ⟨m, hm⟩
  · obtain ⟨m, hm⟩ := key a Ha hCa hsa hA
    exact ⟨m, hm⟩

end AhlbergHoffman.Bigeo.Part1
