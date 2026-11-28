/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Ordinary.Core.Terminal
import AhlbergHoffman.Infra.Shape.Radial

/-!
# Width transfer: two limits that differ give a limsup and a liminf that differ

Source: Part I, Section 11 (keep the original terminal sequences realizing
`P` and `Q`; once the passage times from the two fixed starts agree in `ω` and `ω'` along the contact, both limits
are limits of differences of `ω'`, so `ω'` has positive ordinary width).

* `WidthTransferAux.limsup_ne_liminf_of_tendsto`: a bounded function along a filter that has two sequential limits
  `b < a` has `liminf ≤ b < a ≤ limsup`;
* `WidthTransferAux.limsup_ne_liminf_of_agree`: if the passage times of `ω` and `ω'` from `x'` and `y'` agree along
  the contact `K` and two ordinary limits of `ω` at `K` differ at `(x', y')`, then the `limsup` and `liminf` of the
  differences of `ω'` at `(x', y')` along `z → K` differ.
-/

public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.WidthTransferAux

open AhlbergHoffman

/-- A bounded real function along a filter, with two sequential limits `b < a` along sequences tending to the filter,
has `limsup ≠ liminf`. -/
theorem limsup_ne_liminf_of_tendsto {α : Type*} {F : Filter α} {f : α → ℝ} {z w : ℕ → α}
    (hz : Tendsto z atTop F) (hw : Tendsto w atTop F) {a b : ℝ}
    (hza : Tendsto (fun n => f (z n)) atTop (𝓝 a)) (hwb : Tendsto (fun n => f (w n)) atTop (𝓝 b))
    (hab : b < a) (hup : IsBoundedUnder (· ≤ ·) F f) (hlo : IsBoundedUnder (· ≥ ·) F f) :
    limsup f F ≠ liminf f F := by
  have h1 : a ≤ limsup f F := by
    by_contra h
    replace h := not_le.1 h
    have hm : (limsup f F + a) / 2 < a := by linarith
    have hfreq : ∃ᶠ y in F, (limsup f F + a) / 2 ≤ f y :=
      hz.frequently ((hza.eventually (lt_mem_nhds hm)).mono fun n hn => hn.le).frequently
    have := le_limsup_of_frequently_le hfreq hup
    linarith
  have h2 : liminf f F ≤ b := by
    by_contra h
    replace h := not_le.1 h
    have hm : b < (liminf f F + b) / 2 := by linarith
    have hfreq : ∃ᶠ y in F, f y ≤ (liminf f F + b) / 2 :=
      hw.frequently ((hwb.eventually (gt_mem_nhds hm)).mono fun n hn => hn.le).frequently
    have := liminf_le_of_frequently_le hfreq hlo
    linarith
  exact (lt_of_le_of_lt h2 (lt_of_lt_of_le hab h1)).ne'

/-- If the passage times of `ω` and `ω'` from `x'` and from `y'` agree along `z → K`, and two ordinary limits of `ω`
at `K` differ at `(x', y')`, then the limsup and liminf of `T_{ω'}(x', z) - T_{ω'}(y', z)` along `z → K` differ. -/
theorem limsup_ne_liminf_of_agree (ω ω' : Config) {K : Set Plane} {Pl Ql : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hPl : IsContactLimit ω K Pl) (hQl : IsContactLimit ω K Ql) {x' y' : ℤ × ℤ}
    (hne : Pl x' y' ≠ Ql x' y')
    (hag : ∀ᶠ z in toContact K, passageTime ω x' z = passageTime ω' x' z ∧
      passageTime ω y' z = passageTime ω' y' z) :
    Filter.limsup (fun z : ℤ × ℤ => (passageTime ω' x' z : ℝ) - passageTime ω' y' z) (toContact K) ≠
      Filter.liminf (fun z : ℤ × ℤ => (passageTime ω' x' z : ℝ) - passageTime ω' y' z) (toContact K) := by
  obtain ⟨z, hz, hzl⟩ := hPl
  obtain ⟨w, hw, hwl⟩ := hQl
  set f : ℤ × ℤ → ℝ := fun z => (passageTime ω' x' z : ℝ) - passageTime ω' y' z with hf
  have hzf : Tendsto (fun n => f (z n)) atTop (𝓝 (Pl x' y')) :=
    (hzl x' y').congr' ((hz.eventually hag).mono fun n hn => by simp only [hf, hn.1, hn.2])
  have hwf : Tendsto (fun n => f (w n)) atTop (𝓝 (Ql x' y')) :=
    (hwl x' y').congr' ((hw.eventually hag).mono fun n hn => by simp only [hf, hn.1, hn.2])
  have hup : IsBoundedUnder (· ≤ ·) (toContact K) f := by
    refine isBoundedUnder_of ⟨(passageTime ω' x' y' : ℝ), fun t => ?_⟩
    have h : (passageTime ω' x' t : ℝ) ≤ passageTime ω' x' y' + passageTime ω' y' t := by
      exact_mod_cast Shape.passageTime_triangle ω' x' y' t
    simp only [hf]
    linarith
  have hlo : IsBoundedUnder (· ≥ ·) (toContact K) f := by
    refine isBoundedUnder_of ⟨-(passageTime ω' x' y' : ℝ), fun t => ?_⟩
    have h : (passageTime ω' y' t : ℝ) ≤ passageTime ω' y' x' + passageTime ω' x' t := by
      exact_mod_cast Shape.passageTime_triangle ω' y' x' t
    rw [Shape.passageTime_symm ω' y' x'] at h
    simp only [hf]
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact limsup_ne_liminf_of_tendsto hw hz hwf hzf h hup hlo
  · exact limsup_ne_liminf_of_tendsto hz hw hzf hwf h hup hlo

end AhlbergHoffman.Ordinary.WidthTransferAux
