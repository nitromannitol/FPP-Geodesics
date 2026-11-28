/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.OrderedPair
public import AhlbergHoffman.A2.PartA.LocalUniquenessAuxPrefixes

/-! # Ordering the lower and upper approximation sequences

A fixed pair strictly inside the canonical interval separates sufficiently
advanced approximants. An empty boundary interval gives the corresponding
weak ordering immediately. These are statements about actual rooted rays.
-/

@[expose] public section

open MeasureTheory Filter Set AhlbergHoffman.Planar
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem expectation_cyc_weak_before {α : Type*} [LinearOrder α] {a b h r : α}
    (hh : Cyc a h b) (hr : Cyc a r b) (hnot : ¬ Cyc a h r) :
    r = h ∨ Cyc a r h := by
  unfold Cyc at *
  grind

theorem expectation_cyc_weak_after {α : Type*} [LinearOrder α] {a b h r : α}
    (hh : Cyc a h b) (hr : Cyc a r b) (hnot : ¬ Cyc r h b) :
    r = h ∨ Cyc h r b := by
  unfold Cyc at *
  grind

theorem expectation_cyc_order_of_inner_bounds {α : Type*} [LinearOrder α]
    {a b hm hp km kp : α} (hpair : Cyc a hm hp) (hpair' : Cyc a hp b)
    (hl : km = hm ∨ Cyc a km hm) (hr : kp = hp ∨ Cyc hp kp b) :
    Cyc a km kp ∧ Cyc a kp b := by
  unfold Cyc at *
  grind

theorem expectation_ae_empty_interval_of_gapEmpty (P : Measure Config)
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    (he : GapEmpty P a b) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x) := by
  obtain ⟨A, B, hA, hB, hempty⟩ := he
  filter_upwards [hempty, hA20 hA hGa, hA20 hB hGb] with ω hω hleft hright x g hg
  simpa only [hleft x, hright x] using hω x g hg

theorem expectation_eventually_ordered_inner_rays {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b hm hp : ℕ → ℤ × ℤ} {km kp : ℕ → ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x)
    (hhm : hm ∈ rays ω x) (hhp : hp ∈ rays ω x)
    (hkm : ∀ n, km n ∈ rays ω x) (hkp : ∀ n, kp n ∈ rays ω x)
    (hpair : EndsCCW a hm hp) (hpair' : EndsCCW a hp b)
    (hki : ∀ n, EndsCCW a (km n) b) (hqi : ∀ n, EndsCCW a (kp n) b)
    (hl : Tendsto km atTop (𝓝 a) ∨
      ∀ n g, g ∈ rays ω x → ¬ EndsCCW a g (km n))
    (hr : Tendsto kp atTop (𝓝 b) ∨
      ∀ n g, g ∈ rays ω x → ¬ EndsCCW (kp n) g b) :
    ∀ᶠ n in atTop, EndsCCW a (km n) (kp n) ∧ EndsCCW a (kp n) b := by
  have hhmint := Barrier.endsCCW_trans_left hω ha hhm hhp hb hpair hpair'
  have hlbound : ∀ᶠ n in atTop,
      rayCode (km n) = rayCode hm ∨ Cyc (rayCode a) (rayCode (km n)) (rayCode hm) := by
    rcases hl with hlim | he
    · have hev := PartA.eventually_endsCCW_of_tendsto hω hhm hb ha hkm hlim hhmint.rotate
      filter_upwards [hev] with n hn
      have horder := Barrier.endsCCW_initial_of_chain hω ha (hkm n) hhm hb (hki n)
        hn.rotate.rotate
      exact Or.inr (treeSBtw_of_endsCCW hω ha (hkm n) hhm horder)
    · exact Filter.Eventually.of_forall fun n => expectation_cyc_weak_before
        (treeSBtw_of_endsCCW hω ha hhm hb hhmint)
        (treeSBtw_of_endsCCW hω ha (hkm n) hb (hki n))
        (fun h => he n hm hhm (Barrier.endsCCW_of_treeSBtw_at_root hω ha hhm (hkm n) h))
  have hrbound : ∀ᶠ n in atTop,
      rayCode (kp n) = rayCode hp ∨ Cyc (rayCode hp) (rayCode (kp n)) (rayCode b) := by
    rcases hr with hlim | he
    · have hev := PartA.eventually_endsCCW_of_tendsto hω ha hhp hb hkp hlim hpair'
      filter_upwards [hev] with n hn
      have horder := Barrier.endsCCW_middle_of_chain hω ha hhp (hkp n) hb hn (hqi n)
      exact Or.inr (treeSBtw_of_endsCCW hω hhp (hkp n) hb horder)
    · exact Filter.Eventually.of_forall fun n => expectation_cyc_weak_after
        (treeSBtw_of_endsCCW hω ha hhp hb hpair')
        (treeSBtw_of_endsCCW hω ha (hkp n) hb (hqi n))
        (fun h => he n hp hhp (Barrier.endsCCW_of_treeSBtw_at_root hω (hkp n) hhp hb h))
  filter_upwards [hlbound, hrbound] with n hn hq
  have ho := expectation_cyc_order_of_inner_bounds
    (treeSBtw_of_endsCCW hω ha hhm hhp hpair)
    (treeSBtw_of_endsCCW hω ha hhp hb hpair') hn hq
  exact ⟨Barrier.endsCCW_of_treeSBtw_at_root hω ha (hkm n) (hkp n) ho.1,
    Barrier.endsCCW_of_treeSBtw_at_root hω ha (hkp n) hb ho.2⟩

end AhlbergHoffman.A2.PartC
