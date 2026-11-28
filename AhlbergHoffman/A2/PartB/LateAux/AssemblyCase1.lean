/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblySource
public import AhlbergHoffman.A2.PartB.LateAux.AssemblyGeom

/-!
# Sources in the narrow-cone case

The narrow-cone case of the late-witness lemma: a good source in the far south-east
region has a witness ray confined near its translated cone, hence avoiding a box and the
half-line from the origin, while the half-line from the source misses the reference.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

/-- The geometric package a contact lemma needs from a source vertex: the frame coordinates `a`,
`b` of `B` put the source low (`b ≤ -10`), the reference `H` outside the band of height `3` around
the west half-line from the source, and the witness ray outside the band around the west half-line
from the origin. -/
def SourceClaim (ω : Config) (C Pr : Set (ℕ → ℤ × ℤ)) (L U H : ℕ → ℤ × ℤ)
    (B : Plane ≃ₗᵢ[ℝ] Plane) (R : ℕ) : Prop :=
  ∃ (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω v ∧ g 0 = v ∧ g ∈ C ∧ g ∈ Pr ∧ EndsIcc L U g ∧
    (B (toPlane v)) 1 ≤ -10 ∧
    (∀ k, (B (toPlane (H k))) 0 ≤ (B (toPlane v)) 0 + 3 →
      3 < |(B (toPlane (H k))) 1 - (B (toPlane v)) 1|) ∧
    (∀ i, (B (toPlane (g i))) 0 ≤ 3 → 3 < |(B (toPlane (g i))) 1|) ∧
    ∀ j, (R : ℤ) < max |(g j).1| |(g j).2|

theorem vertex_cone_slack (B : Plane ≃ₗᵢ[ℝ] Plane) {c M : ℝ} (hc : 0 ≤ c) {x y : Plane}
    (hy : c * |(B y) 1| ≤ (B y) 0) (hd : dist x y ≤ M) :
    c * |(B x) 1| ≤ (B x) 0 + (1 + c) * M := by
  have e0 := abs_coord_le_norm B (x - y) 0
  have e1 := abs_coord_le_norm B (x - y) 1
  rw [← dist_eq_norm] at e0 e1
  have a0 := abs_le.mp (e0.trans hd)
  rw [map_sub, PiLp.sub_apply] at a0
  have h1 : |(B x) 1| ≤ |(B y) 1| + M := by
    have := abs_sub_abs_le_abs_sub ((B x) 1) ((B y) 1)
    rw [map_sub, PiLp.sub_apply] at e1
    have := e1.trans' (abs_sub_abs_le_abs_sub ((B x) 1) ((B y) 1))
    linarith [this, hd]
  have := mul_le_mul_of_nonneg_left h1 hc
  nlinarith only [this, hy, a0]

theorem source_case1 {ω : Config} {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {C Pr : Config → Set (ℕ → ℤ × ℤ)} {A : Plane ≃ₗᵢ[ℝ] Plane}
    (hS : Setup ω (FL ω) (FU ω) A) (hc : CovData ω FL FU C Pr)
    (B : Plane ≃ₗᵢ[ℝ] Plane) (hB0 : ∀ p, (B p) 0 = (A p) 0) (hB1 : ∀ p, |(B p) 1| = |(A p) 1|)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) {m : ℕ}
    {H : ℕ → ℤ × ℤ} (hH : H ∈ rays ω 0) (hHfin : (badSet A c H).Finite)
    {R : ℕ} {n : ℝ} (hn : 0 < n)
    (hn1 : 2 * R + m + 8 ≤ c * n / 4)
    (hn2 : (1 + c) * ((badSet A c H).ncard : ℝ) < c * n / 2)
    {v : ℤ × ℤ} (hv : latticeShift v ω ∈ sourceEvent C Pr FL FU A c m)
    (hvr : c * n / 4 ≤ (B (toPlane v)) 0 ∧ (B (toPlane v)) 0 ≤ c * n / 2)
    (hvs : (B (toPlane v)) 1 ≤ -(5 / 4) * n) :
    SourceClaim ω (C ω) (Pr ω) (FL ω 0) (FU ω 0) H B R := by
  obtain ⟨g, hgr, hg0, hgC, hgP, hgs, hconf⟩ :=
    source_unpack hS hc (κ := c) ⟨by linarith, by linarith⟩ hv
  have hmargin : ∀ i, (B (toPlane v)) 0 - (m + 1) ≤
      (B (toPlane (g i))) 0 + 0 * |(B (toPlane (g i))) 1| := by
    intro i
    obtain ⟨p, hp, hd⟩ := hconf i
    have hp' : -0 * |(B p) 1| ≤ (B p) 0 := by
      rw [hB0]
      have : 0 ≤ c * |(A p) 1| := by positivity
      linarith
    have := margin_of_cone_nbhd B (c := 0) (M := (m : ℝ) + 1) le_rfl (v := v) (w := g i) hp' hd
    simpa using this
  have hmR : (m : ℝ) ≤ c * n / 4 - 2 * R - 8 := by linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hcn : c * n ≤ n / 2 := by nlinarith [mul_le_mul_of_nonneg_right hc1 hn.le]
  refine ⟨v, g, hgr, hg0, hgC, hgP, hgs, by linarith, ?_, ?_, ?_⟩
  · have hverts : ∀ i, c * |(B (toPlane (H i))) 1| ≤
        (B (toPlane (H i))) 0 + (1 + c) * ((badSet A c H).ncard : ℝ) := by
      intro i
      have hset : {i : ℕ | (A (toPlane (H i - 0))) 0 < c * |(A (toPlane (H i - 0))) 1|} =
          badSet A c H := by
        ext i; simp [badSet]
      obtain ⟨j, -, hgood, hdist⟩ := ray_vertex_near_cone_of_ncard_bad hH A (c := c)
        (m := (badSet A c H).ncard) (by rw [hset]) (by rw [hset]; exact hHfin) i
      simp only [sub_zero] at hgood hdist
      exact vertex_cone_slack B hc0.le (by rw [hB0, hB1]; exact hgood) hdist
    intro k hk
    have h1 := hverts k
    have h2 := neg_abs_le ((B (toPlane (H k))) 1)
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    by_contra hcon
    push Not at hcon
    have h3 : 5 * (n : ℝ) / 4 - 3 ≤ |(B (toPlane (H k))) 1| := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hc0.le
    nlinarith
  · intro i hi
    exfalso
    linarith [hmargin i, hvr.1]
  · intro j
    exact lt_max_of_margin B (c := 0) (a := (B (toPlane v)) 0 - (m + 1)) le_rfl R (g j)
      (by linarith [hvr.1]) (hmargin j)

end AhlbergHoffman.A2.PartB.Late
