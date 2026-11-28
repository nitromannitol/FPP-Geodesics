/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.PartB.EnvelopeAux
public import AhlbergHoffman.A2.PartB.EnvelopeAuxB11
public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Rayb.Cocycle
public import AhlbergHoffman.R418.Trap.Compact

/-!
# The segment estimate and the direction inclusion as helper theorems

The premises are the conclusions of the comparison of ends and slopes, of the endpoint slope proposition, of
the fact that the slope of a canonical family is supporting, and of the finite envelope.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB

theorem ae_gap_segment_core (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
        ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA26 : ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ p : Plane, μ.1 p = 1 →
      (supportSet μ p).extremePoints ℝ ⊆ slopeSet P)
    (hA38 : ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r → IsSupporting μ r)
    (hBT : ∀ {ω : Config}, IsMetricConfig ω → ∀ (S : Finset (Plane →L[ℝ] ℝ))
      (h : (Plane →L[ℝ] ℝ) → ℕ → ℤ × ℤ), (∀ s ∈ S, h s ∈ rays ω (h s 0)) →
      ∀ (B : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℤ × ℤ → ℝ), (∀ s ∈ S, IsBusemann ω (h s) (B s)) →
      ∀ {a b : Plane →L[ℝ] ℝ} (ha : a ∈ S), b ∈ S →
      (∀ s ∈ S, s ≠ a → s ≠ b → EndsCCW (h b) (h s) (h a)) →
      ∀ {g : ℕ → ℤ × ℤ}, g ∈ rays ω (g 0) → EndsCCW (h a) g (h b) →
      ∀ {Bg : ℤ × ℤ → ℤ × ℤ → ℝ}, IsBusemann ω g Bg → ∀ x y : ℤ × ℤ,
      min (B a x y) (B b x y) - ((passageTime ω x y : ℝ) + S.inf' ⟨a, ha⟩ (fun s => B s x y)) ≤
          Bg x y ∧
        Bg x y ≤ max (B a x y) (B b x y) +
          ((passageTime ω x y : ℝ) - S.sup' ⟨a, ha⟩ (fun s => B s x y)))
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (R : ℝ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x₀ : ℤ × ℤ, ∀ g ∈ rays ω x₀,
      EndsCCW (Ga ω x₀) g (Gb ω x₀) → ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B →
        ∀ x y : ℤ × ℤ, (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
          (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
            min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ B x y ∧
              B x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n := by
  classical
  obtain ⟨μ, hμ, -, -⟩ := A2.exists_isShapeNorm_of_assumptionA2 P hP
  let D : Set (Plane →L[ℝ] ℝ) := slopeSet P
  have hsupport : ∀ u : Plane, ‖u‖ = 1 →
      ∃ r ∈ D, Convex.IsSupporting μ.1 r ∧ r u = μ.1 u := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h
      simp [h] at hu
    have hμu : μ.1 u ≠ 0 := fun h => hu0 (μ.2 u h)
    have hμupos : 0 < μ.1 u := Convex.pos_of_ne_zero μ.2 hu0
    let p : Plane := (μ.1 u)⁻¹ • u
    have hp1 : μ.1 p = 1 := by
      dsimp [p]
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hμupos,
        inv_mul_cancel₀ hμupos.ne']
    have hp0 : p ≠ 0 := by
      intro hp
      have : u = 0 := by
        have := congrArg (fun v : Plane => (μ.1 u) • v) hp
        simpa [p, smul_smul, hμu, one_smul] using this
      exact hu0 this
    obtain ⟨r₀, hr₀⟩ := Convex.exists_isSupportAt μ.2 hp0
    have hmem : r₀ ∈ supportSet μ p := by
      rw [mem_supportSet]
      exact ⟨Convex.IsSupportAt.isSupporting μ.2 hp0 hr₀, hr₀.2.trans hp1⟩
    have hcompact := isCompact_supportSet_b11 μ p hp1
    obtain ⟨r, hrExtreme⟩ := hcompact.extremePoints_nonempty ⟨r₀, hmem⟩
    have hrMem : r ∈ supportSet μ p := (mem_extremePoints.mp hrExtreme).1
    have hrD := hA26 μ hμ p hp1 hrExtreme
    have hrp : r p = 1 := hrMem.2
    have hru : r u = μ.1 u := by
      have hmul : (μ.1 u)⁻¹ * r u = 1 := by
        simpa [p, map_smul, smul_eq_mul] using hrp
      field_simp [hμu] at hmul
      linarith
    exact ⟨r, by simpa [D] using hrD, hrMem.1, hru⟩
  let G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ := fun s =>
    if hsa : s = a then Ga else if hsb : s = b then Gb else
      if hs : s ∈ slopeSet P then Classical.choose (by simpa [slopeSet] using hs) else Ga
  have hG : ∀ s ∈ D, IsCanonicalFamily P (G s) s := by
    intro s hs
    by_cases hsa : s = a
    · subst s
      simpa [G] using hGa
    by_cases hsb : s = b
    · subst s
      simpa [G, hsa] using hGb
    have hs' : s ∈ slopeSet P := by simpa [D] using hs
    dsimp only [G]
    rw [dite_eq_right hsa, dite_eq_right hsb, dite_eq_left hs']
    exact Classical.choose_spec (show ∃ H, IsCanonicalFamily P H s from by
      simpa [slopeSet] using hs')
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  let S : ℕ → Finset (Plane →L[ℝ] ℝ) := fun m => Classical.choose
    (exists_finset_support_approx μ D hsupport hab.1 hab.2.1 (δ := δ m) (by dsimp [δ]; positivity))
  have hSspec (m : ℕ) := Classical.choose_spec
    (exists_finset_support_approx μ D hsupport hab.1 hab.2.1 (δ := δ m) (by dsimp [δ]; positivity))
  have horder : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ s ∈ S m, ∀ x : ℤ × ℤ,
      (EndsCCW (G b ω x) (G s ω x) (G a ω x) ↔ SlopeCCW b s a) := by
    apply ae_all_iff.2
    intro m
    let : Countable {s : Plane →L[ℝ] ℝ // s ∈ S m} :=
      (S m).finite_toSet.countable.to_subtype
    have hm : ∀ᵐ ω ∂P, ∀ s : {s : Plane →L[ℝ] ℝ // s ∈ S m}, ∀ x : ℤ × ℤ,
        (EndsCCW (G b ω x) (G s.1 ω x) (G a ω x) ↔ SlopeCCW b s.1 a) := by
      apply ae_all_iff.2
      intro s
      have hsD : s.1 ∈ D := (hSspec m).2.2.1 s.2
      exact hA21 (hG b hab.2.1) (hG s.1 hsD) (hG a hab.1)
    filter_upwards [hm] with ω hω
    intro s hs x
    exact hω ⟨s, hs⟩ x
  have hlinear : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ s ∈ S m, ∀ x : ℤ × ℤ,
      G s ω x ∈ rays ω x ∧ Coalesce (G s ω 0) (G s ω x) ∧
        ∃ B, IsBusemann ω (G s ω 0) B ∧ R418.AsympLinearTo (B 0) s := by
    apply ae_all_iff.2
    intro m
    let : Countable {s : Plane →L[ℝ] ℝ // s ∈ S m} :=
      (S m).finite_toSet.countable.to_subtype
    have hm : ∀ᵐ ω ∂P, ∀ s : {s : Plane →L[ℝ] ℝ // s ∈ S m}, ∀ x : ℤ × ℤ,
        G s.1 ω x ∈ rays ω x ∧ Coalesce (G s.1 ω 0) (G s.1 ω x) ∧
          ∃ B, IsBusemann ω (G s.1 ω 0) B ∧ R418.AsympLinearTo (B 0) s.1 := by
      apply ae_all_iff.2
      intro s
      have hsD : s.1 ∈ D := (hSspec m).2.2.1 s.2
      obtain ⟨hfamily, hlin⟩ := hG s.1 hsD
      obtain ⟨-, hrays, -, hcoal⟩ := hfamily
      filter_upwards [hrays, hcoal, hlin] with ω hωr hωc hωl
      intro x
      obtain ⟨B, hB, hAsym⟩ := hωl
      exact ⟨hωr x, hωc 0 x, B, hB, hAsym⟩
    filter_upwards [hm] with ω hω
    intro s hs x
    exact hω ⟨s, hs⟩ x
  have hμsupportA : Convex.IsSupporting μ.1 a :=
    hA38 μ hμ hGa
  have hμsupportB : Convex.IsSupporting μ.1 b :=
    hA38 μ hμ hGb
  have hmetric := A2.ae_isMetricConfig P hP
  have hroots := A2.ae_forall_root_tendsto_of_isShapeNorm hP.ergodic.1 hμ
  have hremote := A2.ae_remote_roots_of_isShapeNorm hP.ergodic hμ
  filter_upwards [hmetric, hroots, hremote, horder, hlinear] with ω hωmetric hωroots hωremote hωorder hωlinear
  intro ε hε
  let R' := max R 0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / (16 * R' + 4) by
    dsimp [R']; positivity)
  have hδbound : δ m * (4 * R') ≤ ε / 4 := by
    have hm' : δ m < ε / (16 * R' + 4) := by
      simpa [δ] using hm
    dsimp [δ] at hm'
    have hR'nonneg : 0 ≤ R' := by dsimp [R']; positivity
    have hfac : (ε / (16 * R' + 4)) * (4 * R') ≤ ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [hε]
    exact (mul_le_mul_of_nonneg_right hm'.le (mul_nonneg (by positivity) hR'nonneg)).trans hfac
  obtain ⟨Bsel, hBsel⟩ := Classical.axiomOfChoice (fun s : {s : Plane →L[ℝ] ℝ // s ∈ S m} =>
    ((hωlinear m s.1 s.2 (0 : ℤ × ℤ)).2.2))
  have hBusch (s : {s : Plane →L[ℝ] ℝ // s ∈ S m}) :
      IsBusemann ω (G s.1 ω 0) (Bsel s) ∧ R418.AsympLinearTo (Bsel s 0) s.1 :=
    hBsel s
  let Benv : (Plane →L[ℝ] ℝ) → ℤ × ℤ → ℤ × ℤ → ℝ := fun s =>
    if hs : s ∈ S m then Bsel ⟨s, hs⟩ else fun _ _ => 0
  have hBenvEq (s : Plane →L[ℝ] ℝ) (hs : s ∈ S m) : Benv s = Bsel ⟨s, hs⟩ := by
    dsimp [Benv]
    rw [dite_eq_left hs]
  have hBlinear : ∀ᶠ n : ℕ in atTop, ∀ s ∈ S m, ∀ x y : ℤ × ℤ,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
      (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |Benv s x y - s (toPlane (y - x))| ≤ (ε / 8) * n := by
    rw [eventually_all_finset]
    intro s hs
    have htemp := eventually_busemann_linear_box (hBusch ⟨s, hs⟩).1
      (hBusch ⟨s, hs⟩).2 R (ε / 8) (by positivity)
    filter_upwards [htemp] with n hn
    rw [hBenvEq s hs]
    exact hn
  have hTlinear : ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) →
      (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |(passageTime ω x y : ℝ) - μ.1 (toPlane (y - x))| ≤ (ε / 4) * n :=
    A2.moving_roots_of_remote_roots ω (fun z => μ.1 (toPlane z)) hωremote hωroots R (ε / 4)
      (by positivity)
  filter_upwards [hBlinear, hTlinear, eventually_ge_atTop 1] with n hBn hTn hn1
  intro x₀ g hg hbetween B hB x y hx hy
  let ray : (Plane →L[ℝ] ℝ) → ℕ → ℤ × ℤ := fun s k => G s ω x₀ k
  have hray (s : Plane →L[ℝ] ℝ) (hs : s ∈ S m) : ray s ∈ rays ω x₀ :=
    (hωlinear m s hs x₀).1
  have hlinAt (s : Plane →L[ℝ] ℝ) (hs : s ∈ S m) :
      IsBusemann ω (ray s) (Benv s) ∧ R418.AsympLinearTo (Benv s 0) s := by
    have hcoal := (hωlinear m s hs x₀).2.1
    have hB' := R418.IsBusemann.of_coalesce (hBusch ⟨s, hs⟩).1 hcoal
    rw [hBenvEq s hs]
    exact ⟨by simpa [ray] using hB', (hBusch ⟨s, hs⟩).2⟩
  have hshapeBox : |(passageTime ω x y : ℝ) - μ.1 (toPlane (y - x))| ≤ (ε / 4) * n :=
    hTn x y hx hy
  have hRnonneg : 0 ≤ R := by
    have hRn : 0 ≤ R * (n : ℝ) := (abs_nonneg (x.1 : ℝ)).trans hx.1
    exact (mul_nonneg_iff_of_pos_right (by exact_mod_cast hn1 : (0 : ℝ) < n)).mp hRn
  have hnormx : ‖toPlane x‖ ≤ 2 * R' * n := by
    calc
      ‖toPlane x‖ ≤ |(x.1 : ℝ)| + |(x.2 : ℝ)| := R418.norm_toPlane_le_abs_add_abs x
      _ ≤ R * n + R * n := add_le_add hx.1 hx.2
      _ = 2 * R' * n := by simp [R', max_eq_left hRnonneg]; ring
  have hnormy : ‖toPlane y‖ ≤ 2 * R' * n := by
    calc
      ‖toPlane y‖ ≤ |(y.1 : ℝ)| + |(y.2 : ℝ)| := R418.norm_toPlane_le_abs_add_abs y
      _ ≤ R * n + R * n := add_le_add hy.1 hy.2
      _ = 2 * R' * n := by simp [R', max_eq_left hRnonneg]; ring
  have hznorm : ‖toPlane (y - x)‖ ≤ 4 * R' * n := by
    calc
      ‖toPlane (y - x)‖ ≤ ‖toPlane y‖ + ‖toPlane x‖ := by
        rw [R418.toPlane_sub]
        exact norm_sub_le _ _
      _ ≤ 4 * R' * n := by linarith only [hnormx, hnormy]
  have hδn : δ m * ‖toPlane (y - x)‖ ≤ (ε / 4) * n := by
    calc
      δ m * ‖toPlane (y - x)‖ ≤ δ m * (4 * R' * n) :=
        mul_le_mul_of_nonneg_left hznorm (by dsimp [δ]; positivity)
      _ = (δ m * (4 * R')) * n := by ring
      _ ≤ (ε / 4) * n := mul_le_mul_of_nonneg_right hδbound (Nat.cast_nonneg n)
  have hUlower : μ.1 (toPlane (y - x)) - δ m * ‖toPlane (y - x)‖ -
      (ε / 8) * n ≤ (S m).sup' ⟨a, (hSspec m).1⟩ (fun s => Benv s x y) := by
    obtain ⟨s, hsS, hsapprox⟩ := (hSspec m).2.2.2.1 (toPlane (y - x))
    have hsErr := hBn s hsS x y hx hy
    have hsLower : s (toPlane (y - x)) - (ε / 8) * n ≤ Benv s x y := by
      linarith only [(abs_le.mp hsErr).1]
    have hsSup := Finset.le_sup' (fun s => Benv s x y) hsS
    linarith only [hsLower, hsSup, hsapprox]
  have hLupper : (S m).inf' ⟨a, (hSspec m).1⟩ (fun s => Benv s x y) ≤
      -μ.1 (toPlane (y - x)) + δ m * ‖toPlane (y - x)‖ + (ε / 8) * n := by
    obtain ⟨s, hsS, hsapprox⟩ := (hSspec m).2.2.2.2 (toPlane (y - x))
    have hsErr := hBn s hsS x y hx hy
    have hsUpper : Benv s x y ≤ s (toPlane (y - x)) + (ε / 8) * n := by
      linarith only [(abs_le.mp hsErr).2]
    have hsInf := Finset.inf'_le (fun s => Benv s x y) hsS
    linarith only [hsUpper, hsInf, hsapprox]
  have hTminusSup : (passageTime ω x y : ℝ) -
      (S m).sup' ⟨a, (hSspec m).1⟩ (fun s => Benv s x y) ≤
        (ε / 4) * n + δ m * ‖toPlane (y - x)‖ + (ε / 8) * n := by
    have hTupper := (abs_le.mp hshapeBox).2
    linarith only [hTupper, hUlower]
  have hTplusInf : (passageTime ω x y : ℝ) +
      (S m).inf' ⟨a, (hSspec m).1⟩ (fun s => Benv s x y) ≤
        (ε / 4) * n + δ m * ‖toPlane (y - x)‖ + (ε / 8) * n := by
    have hTlower := (abs_le.mp hshapeBox).2
    linarith only [hTlower, hLupper]
  have hBaErr := hBn a (hSspec m).1 x y hx hy
  have hBbErr := hBn b (hSspec m).2.1 x y hx hy
  have hminEnd : min (a (toPlane (y - x))) (b (toPlane (y - x))) - (ε / 8) * n ≤
      min (Benv a x y) (Benv b x y) := by
    have haLower : a (toPlane (y - x)) - (ε / 8) * n ≤ Benv a x y := by
      linarith only [(abs_le.mp hBaErr).1]
    have hbLower : b (toPlane (y - x)) - (ε / 8) * n ≤ Benv b x y := by
      linarith only [(abs_le.mp hBbErr).1]
    rcases le_total (a (toPlane (y - x))) (b (toPlane (y - x))) with hab' | hba'
    · rw [min_eq_left hab']
      apply le_min
      · exact haLower
      · linarith only [hbLower, hab']
    · rw [min_eq_right hba']
      apply le_min
      · linarith only [haLower, hba']
      · exact hbLower
  have hmaxEnd : max (Benv a x y) (Benv b x y) ≤
      max (a (toPlane (y - x))) (b (toPlane (y - x))) + (ε / 8) * n := by
    have haUpper : Benv a x y ≤ a (toPlane (y - x)) + (ε / 8) * n := by
      linarith only [(abs_le.mp hBaErr).2]
    have hbUpper : Benv b x y ≤ b (toPlane (y - x)) + (ε / 8) * n := by
      linarith only [(abs_le.mp hBbErr).2]
    apply max_le
    · linarith only [haUpper, le_max_left (a (toPlane (y - x))) (b (toPlane (y - x)))]
    · linarith only [hbUpper, le_max_right (a (toPlane (y - x))) (b (toPlane (y - x)))]
  have hg' : g ∈ rays ω (g 0) := by simpa [hg.1] using hg
  have hbetween' : EndsCCW (ray a) g (ray b) := by
    simpa [ray, G, hab.2.2.1.symm] using hbetween
  have hbound := hBT hωmetric (S m) ray
    (fun s hs => by
      have hr := hray s hs
      simpa [ray, hr.1] using hr) Benv (fun s hs => (hlinAt s hs).1)
    (a := a) (b := b) (hSspec m).1 (hSspec m).2.1
    (by
      intro s hs hsa hsb
      have hsD : s ∈ D := (hSspec m).2.2.1 hs
      have hsupported := hA38 μ hμ (hG s hsD)
      have hsl := slopeCCW_reverse_of_not hμsupportA hμsupportB hsupported
        hab.2.2.1 hsa.symm hsb.symm (hab.2.2.2 s hsD)
      exact (hωorder m s hs x₀).2 hsl)
    (g := g) hg' hbetween' hB x y
  rcases hbound with ⟨hboundLower, hboundUpper⟩
  have hminLower := (abs_le.mp hBaErr).1
  have hminLowerB := (abs_le.mp hBbErr).1
  have hmaxUpper := (abs_le.mp hBaErr).2
  have hmaxUpperB := (abs_le.mp hBbErr).2
  constructor
  · calc
      min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤
          min (Benv a x y) (Benv b x y) -
            ((passageTime ω x y : ℝ) + (S m).inf' ⟨a, (hSspec m).1⟩ (fun s => Benv s x y)) := by
              linarith only [hminEnd, hTplusInf, hδn,
                mul_nonneg hε.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      _ ≤ B x y := hboundLower
  · calc
      B x y ≤ max (Benv a x y) (Benv b x y) +
          ((passageTime ω x y : ℝ) - (S m).sup' ⟨a, (hSspec m).1⟩ (fun s => Benv s x y)) := hboundUpper
      _ ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n := by
        linarith only [hmaxEnd, hTminusSup, hδn,
          mul_nonneg hε.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem ae_gap_dir_subset_core (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hA38 : ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
      {r : Plane →L[ℝ] ℝ}, IsCanonicalFamily P G r → IsSupporting μ r)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {a b : Plane →L[ℝ] ℝ}
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b)
    (hsegment : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x₀ : ℤ × ℤ, ∀ g ∈ rays ω x₀,
      EndsCCW (Ga ω x₀) g (Gb ω x₀) → ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g B →
        ∀ x y : ℤ × ℤ, (|(x.1 : ℝ)| ≤ (2 : ℝ) * n ∧ |(x.2 : ℝ)| ≤ (2 : ℝ) * n) →
          (|(y.1 : ℝ)| ≤ (2 : ℝ) * n ∧ |(y.2 : ℝ)| ≤ (2 : ℝ) * n) →
            min (a (toPlane (y - x))) (b (toPlane (y - x))) - ε * n ≤ B x y ∧
              B x y ≤ max (a (toPlane (y - x))) (b (toPlane (y - x))) + ε * n) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) →
      dir g ⊆ contactArc μ a ∪ contactArc μ b := by
  have hmetric := A2.ae_isMetricConfig P hP
  have hshape := A2.ae_forall_root_tendsto_of_isShapeNorm hP.ergodic.1 hμ
  have hsa := hA38 μ hμ hGa
  have hsb := hA38 μ hμ hGb
  filter_upwards [hsegment, hmetric, hshape] with ω hsegment hmetric hshape
  intro x g hg hEnds
  have hesc : Tendsto g atTop cofinite := R418.Trap.tendsto_cofinite_of_mem_rays hmetric.1 hg
  have hnormG : Tendsto (fun k => ‖toPlane (g k)‖) atTop atTop :=
    Shape.tendsto_norm_toPlane_cofinite.comp hesc
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hg.2
  have hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (passageTime ω x (g k) : ℝ) / ‖toPlane (g k - x)‖ ≤
        max (a (unitDir (g k - x))) (b (unitDir (g k - x))) + ε := by
    intro ε hε
    let N : ℕ → ℕ := fun k => ⌈‖toPlane (g k)‖⌉₊
    have hN : Tendsto N atTop atTop := by
      apply tendsto_atTop.2
      intro m
      filter_upwards [hnormG.eventually (eventually_ge_atTop (m : ℝ))] with k hk
      exact_mod_cast (le_trans hk (Nat.le_ceil ‖toPlane (g k)‖))
    have hsegmentε := hsegment (ε / 4) (by positivity : 0 < ε / 4)
    have hNsegment := hN.eventually hsegmentε
    have hNroot : ∀ᶠ k : ℕ in atTop, ⌈‖toPlane x‖⌉₊ ≤ N k :=
      hN.eventually (eventually_ge_atTop ⌈‖toPlane x‖⌉₊)
    have hrDisp : Tendsto (fun k => ‖toPlane (g k - x)‖) atTop atTop := by
      have hsubesc : Tendsto (fun k => g k - x) atTop cofinite := by
        have hinj : Function.Injective (fun z : ℤ × ℤ => z - x) := by
          intro z w h
          have h' := congrArg (fun q : ℤ × ℤ => q + x) h
          simpa using h'
        exact hinj.tendsto_cofinite.comp hesc
      exact Shape.tendsto_norm_toPlane_cofinite.comp hsubesc
    have hratio : ∀ᶠ k : ℕ in atTop,
        (N k : ℝ) ≤ 2 * ‖toPlane (g k - x)‖ := by
      filter_upwards [hrDisp.eventually (eventually_ge_atTop (‖toPlane x‖ + 1))] with k hk
      have hceil := Nat.ceil_lt_add_one (norm_nonneg (toPlane (g k)))
      have htri : ‖toPlane (g k)‖ ≤ ‖toPlane (g k - x)‖ + ‖toPlane x‖ := by
        have heq : toPlane (g k) = toPlane (g k - x) + toPlane x := by
          rw [R418.toPlane_sub]
          abel
        rw [heq]
        exact norm_add_le _ _
      have hx : ‖toPlane x‖ ≤ ‖toPlane (g k - x)‖ := by linarith only [hk]
      have : (N k : ℝ) < 2 * ‖toPlane (g k - x)‖ := by
        dsimp [N] at hceil ⊢
        linarith only [hceil, htri, hk]
      exact this.le
    have hboxes : ∀ᶠ k : ℕ in atTop,
        (|(x.1 : ℝ)| ≤ 2 * (N k) ∧ |(x.2 : ℝ)| ≤ 2 * (N k)) ∧
          (|((g k).1 : ℝ)| ≤ 2 * (N k) ∧ |((g k).2 : ℝ)| ≤ 2 * (N k)) := by
      filter_upwards [hNroot] with k hk
      have hxnorm : ‖toPlane x‖ ≤ (N k : ℝ) := by
        exact (Nat.le_ceil ‖toPlane x‖).trans (Nat.cast_le.2 hk)
      have hynorm : ‖toPlane (g k)‖ ≤ (N k : ℝ) := Nat.le_ceil _
      have hN0 : (0 : ℝ) ≤ N k := Nat.cast_nonneg _
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact (Shape.abs_fst_le_norm_toPlane x).trans (by linarith only [hxnorm, hN0])
      · exact (Shape.abs_snd_le_norm_toPlane x).trans (by linarith only [hxnorm, hN0])
      · exact (Shape.abs_fst_le_norm_toPlane (g k)).trans (by linarith only [hynorm, hN0])
      · exact (Shape.abs_snd_le_norm_toPlane (g k)).trans (by linarith only [hynorm, hN0])
    have hraw : ∀ᶠ k : ℕ in atTop,
        (passageTime ω x (g k) : ℝ) ≤
          max (a (toPlane (g k - x))) (b (toPlane (g k - x))) + (ε / 4) * (N k) := by
      filter_upwards [hNsegment, hboxes] with k henv hbox
      obtain ⟨_, hupper⟩ := henv x g hg hEnds B hB x (g k) hbox.1 hbox.2
      have hcal : B x (g k) = (passageTime ω x (g k) : ℝ) := by
        simpa [hg.1] using R418.isBusemann_calibration hB hg.2 (Nat.zero_le k)
      rw [← hcal]
      exact hupper
    have hrpos : ∀ᶠ k : ℕ in atTop, 0 < ‖toPlane (g k - x)‖ :=
      hrDisp.eventually (eventually_gt_atTop 0)
    filter_upwards [hraw, hratio, hrpos] with k hraw hratio hrpos
    have ha : a (unitDir (g k - x)) = a (toPlane (g k - x)) / ‖toPlane (g k - x)‖ := by
      simp [unitDir, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hb : b (unitDir (g k - x)) = b (toPlane (g k - x)) / ‖toPlane (g k - x)‖ := by
      simp [unitDir, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hmax : max (a (toPlane (g k - x))) (b (toPlane (g k - x))) /
        ‖toPlane (g k - x)‖ = max (a (unitDir (g k - x))) (b (unitDir (g k - x))) := by
      rw [← max_div_div_right (le_of_lt hrpos), ← ha, ← hb]
    have hdiv := (div_le_div_iff_of_pos_right hrpos).2 hraw
    rw [add_div, hmax] at hdiv
    have hsmall : (ε / 4) * (N k : ℝ) / ‖toPlane (g k - x)‖ ≤ ε := by
      rw [div_le_iff₀ hrpos]
      calc
        (ε / 4) * (N k : ℝ) ≤ (ε / 4) * (2 * ‖toPlane (g k - x)‖) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = (ε / 2) * ‖toPlane (g k - x)‖ := by ring
        _ ≤ ε * ‖toPlane (g k - x)‖ := by linarith only [mul_pos hε hrpos]
    linarith only [hdiv, hsmall]
  exact dir_mem_contact_of_normalized_upper μ a b x ω (hshape x) hesc hsa hsb hupper

end AhlbergHoffman.A2.PartB
