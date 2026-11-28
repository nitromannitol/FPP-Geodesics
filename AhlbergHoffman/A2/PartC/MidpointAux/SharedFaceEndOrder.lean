/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Angles
public import AhlbergHoffman.A2.PartC.WedgeAux.OuterConeArcs.Box

/-! # End order for three distinct genuine directions -/

@[expose] public section

open Set Filter AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem endsCCW_of_eventually_argCCW {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b c : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x)
    (hb : b ∈ rays ω x) (hc : c ∈ rays ω x) (M : ℕ)
    (hangle : ∀ {ka kb kc : ℕ}, M ≤ ka → M ≤ kb → M ≤ kc →
      ArgCCW (InnerCone.complexOfPlane (unitDir (a ka)))
        (InnerCone.complexOfPlane (unitDir (b kb)))
        (InnerCone.complexOfPlane (unitDir (c kc)))) : EndsCCW a b c := by
  have hra := Glue.isRay_planar hω.1 ha.2
  have hrb := Glue.isRay_planar hω.1 hb.2
  have hrc := Glue.isRay_planar hω.1 hc.2
  obtain ⟨R, -, hR, hRa, hRb, hRc⟩ := exists_enclosing_square a b c (M + 1) 0 le_rfl
  refine eventually_atTop.mpr ⟨R.toNat, fun n hn => ?_⟩
  have hRn : R ≤ (n : ℤ) := by omega
  have hin (f : ℕ → ℤ × ℤ) (hf : ∀ i ≤ M + 1, InBox R (f i))
      (i : ℕ) (hi : i ≤ M + 1) : InClosedBox n (f i) := by
    have h := hf i hi
    unfold InBox at h
    unfold InClosedBox
    omega
  obtain ⟨ka, hva⟩ := exists_isLastVisit hra (hin a hRa 0 (Nat.zero_le _))
  obtain ⟨kb, hvb⟩ := exists_isLastVisit hrb (hin b hRb 0 (Nat.zero_le _))
  obtain ⟨kc, hvc⟩ := exists_isLastVisit hrc (hin c hRc 0 (Nat.zero_le _))
  have hk (f : ℕ → ℤ × ℤ) (k : ℕ) (hv : IsLastVisit f n k)
      (hi : InClosedBox n (f (M + 1))) : M ≤ k := by
    by_contra h
    have hout := hv.2 (M + 1) (by omega)
    have hi' := inClosedBox_iff_max_abs_le.mp hi
    omega
  have h := hangle (hk a ka hva (hin a hRa _ le_rfl))
    (hk b kb hvb (hin b hRb _ le_rfl)) (hk c kc hvc (hin c hRc _ le_rfl))
  have hne (f : ℕ → ℤ × ℤ) (k : ℕ)
      (h : InnerCone.complexOfPlane (unitDir (f k)) ≠ 0) : toPlane (f k) ≠ 0 := by
    intro he
    apply h
    simp only [unitDir, he, smul_zero, map_zero]
  refine ⟨ka, kb, kc, hva, hvb, hvc, ?_⟩
  have h' := (OuterConeArcs.argCCW_normalize_iff
    (a := toPlane (a ka)) (b := toPlane (b kb)) (c := toPlane (c kc))
    (hne a ka h.1) (hne b kb h.2.1) (hne c kc h.2.2.1)).mp h
  simpa only [InnerCone.complexOfPlane_apply, toPlane, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h'

theorem endsCCW_of_singleton_directions {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b c : ℕ → ℤ × ℤ} (ha : a ∈ rays ω x)
    (hb : b ∈ rays ω x) (hc : c ∈ rays ω x) {u v w : Plane}
    (hda : dir a = {u}) (hdb : dir b = {v}) (hdc : dir c = {w})
    (hccw : ArgCCW (InnerCone.complexOfPlane u) (InnerCone.complexOfPlane v)
      (InnerCone.complexOfPlane w)) : EndsCCW a b c := by
  have hla : Tendsto (fun n => unitDir (a n)) atTop (𝓝 u) := by
    simpa only [hda, nhdsSet_singleton] using OuterConeArcs.ray_tendsto_dir hω ha
  have hlb : Tendsto (fun n => unitDir (b n)) atTop (𝓝 v) := by
    simpa only [hdb, nhdsSet_singleton] using OuterConeArcs.ray_tendsto_dir hω hb
  have hlc : Tendsto (fun n => unitDir (c n)) atTop (𝓝 w) := by
    simpa only [hdc, nhdsSet_singleton] using OuterConeArcs.ray_tendsto_dir hω hc
  let T : Set ((Plane × Plane) × Plane) := {t |
    ArgCCW (InnerCone.complexOfPlane t.1.2) (InnerCone.complexOfPlane t.2)
      (InnerCone.complexOfPlane t.1.1)}
  have hTo : IsOpen T := OuterConeArcs.isOpen_argCCW_plane
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hTo ((w, u), v) hccw
  have hUa := hla.eventually (Metric.ball_mem_nhds u hε)
  have hUb := hlb.eventually (Metric.ball_mem_nhds v hε)
  have hUc := hlc.eventually (Metric.ball_mem_nhds w hε)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hUa.and (hUb.and hUc))
  apply endsCCW_of_eventually_argCCW (a := a) (b := b) (c := c) hω ha hb hc M
  intro ka kb kc hka hkb hkc
  apply @hball ((unitDir (c kc), unitDir (a ka)), unitDir (b kb))
  change dist ((unitDir (c kc), unitDir (a ka)), unitDir (b kb)) ((w, u), v) < ε
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_lt (max_lt (hM kc hkc).2.2 (hM ka hka).1) (hM kb hkb).2.1

end AhlbergHoffman.A2.PartC
