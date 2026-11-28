/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Roads.BlockAgreement
public import AhlbergHoffman.Strict.Statements.Roads.RoadRecord
public import AhlbergHoffman.Strict.Roads.Positions

/-! # Finite-window records are invariant under occurrence relabeling

The equality includes the oriented occurrence list, both fractions and the
entire continuous nominal map in every entry.
-/

@[expose] public noncomputable section

open Set

namespace AhlbergHoffman.Strict.Roads

theorem roadRecord_agree_of_reindex {p q : ParametrizedWalk}
    (hp : StrictMono p.1.2) (hq : StrictMono q.1.2) {a b : ℝ} (hab : a ≤ b) (D : ℤ)
    (hl : cutParameter p a = cutParameter q a + D)
    (hr : cutParameter p b = cutParameter q b + D)
    (hpos0 : walkPoint p (cutParameter p a) = walkPoint q (cutParameter q a))
    (hpos1 : walkPoint p (cutParameter p b) = walkPoint q (cutParameter q b))
    (hv : ∀ i : ℤ, ⌊cutParameter p a⌋ ≤ i → i ≤ ⌈cutParameter p b⌉ →
      p.1.1 i = q.1.1 (i - D))
    (hc : ∀ u ∈ Icc (cutParameter p a) (cutParameter p b), p.1.2 u = q.1.2 (u - D)) :
    roadRecord p a b hab = roadRecord q a b hab := by
  classical
  have hlr : cutParameter p a ≤ cutParameter p b := monotone_cutParameter p hab
  have hfloor : ⌊cutParameter p a⌋ = ⌊cutParameter q a⌋ + D := by rw [hl, Int.floor_add_intCast]
  have hceil : ⌈cutParameter p b⌉ = ⌈cutParameter q b⌉ + D := by rw [hr, Int.ceil_add_intCast]
  have hsize : (⌈cutParameter p b⌉ - ⌊cutParameter p a⌋).toNat =
      (⌈cutParameter q b⌉ - ⌊cutParameter q a⌋).toNat := by rw [hfloor, hceil]; congr 1; omega
  simp only [roadRecord, lastParameter_eq_cutParameter_of_strictMono p hp,
    lastParameter_eq_cutParameter_of_strictMono q hq]
  apply Prod.ext
  · exact Prod.ext hpos0 hpos1
  · rw [hsize]
    apply List.filterMap_congr
    intro n hn
    have hn0 : 0 ≤ n := by
      change n ∈ (List.range ((⌈cutParameter q b⌉ - ⌊cutParameter q a⌋).toNat + 1)).flatMap
        (fun v : ℕ => [(v : ℤ)]) at hn
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hn
      have hv' : n = (v : ℤ) := List.mem_singleton.mp hv
      rw [hv']
      exact Int.natCast_nonneg v
    let i : ℤ := ⌊cutParameter p a⌋ + n
    let j : ℤ := ⌊cutParameter q a⌋ + n
    have hij : i = j + D := by dsimp only [i, j]; omega
    have hij' : i - D = j := by omega
    have hi0 : ⌊cutParameter p a⌋ ≤ i := by dsimp only [i]; omega
    have hmax : max (cutParameter p a) (i : ℝ) = max (cutParameter q a) (j : ℝ) + D := by
      rw [hl, hij]
      push_cast
      exact max_add_add_right _ _ _
    have hmin : min (cutParameter p b) ((i : ℝ) + 1) = min (cutParameter q b) ((j : ℝ) + 1) + D := by
      rw [hr, hij]
      push_cast
      rw [show (j : ℝ) + D + 1 = ((j : ℝ) + 1) + D by ring]
      exact min_add_add_right _ _ _
    change (if max (cutParameter p a) (i : ℝ) < min (cutParameter p b) ((i : ℝ) + 1) then _ else _) =
      (if max (cutParameter q a) (j : ℝ) < min (cutParameter q b) ((j : ℝ) + 1) then _ else _)
    split_ifs with hpu hqu hqu
    · have hi1 : i + 1 ≤ ⌈cutParameter p b⌉ := by
        have hh : (i : ℝ) < cutParameter p b :=
          (le_max_right _ _).trans_lt (hpu.trans_le (min_le_left _ _))
        have hh' := hh.trans_le (Int.le_ceil _)
        exact_mod_cast (show (i : ℝ) + 1 ≤ (⌈cutParameter p b⌉ : ℤ) by exact_mod_cast (show i < ⌈cutParameter p b⌉ by exact_mod_cast hh'))
      have hvi := hv i hi0 (by omega)
      have hvi' := hv (i + 1) (by omega) hi1
      rw [hij'] at hvi
      rw [show i + 1 - D = j + 1 by omega] at hvi'
      congr 1
      apply Prod.ext
      · exact Prod.ext hvi hvi'
      · apply Prod.ext
        · apply Prod.ext
          · change max (cutParameter p a) (i : ℝ) - i = max (cutParameter q a) (j : ℝ) - j
            rw [hmax, hij]
            push_cast
            ring
          · change min (cutParameter p b) ((i : ℝ) + 1) - i =
              min (cutParameter q b) ((j : ℝ) + 1) - j
            rw [hmin, hij]
            push_cast
            ring
        · apply ContinuousMap.ext
          intro t
          have ht0 : 0 ≤ (t : ℝ) := t.property.1
          have ht1 : (t : ℝ) ≤ 1 := t.property.2
          have hu : max (cutParameter p a) (i : ℝ) + (t : ℝ) *
              (min (cutParameter p b) ((i : ℝ) + 1) - max (cutParameter p a) (i : ℝ)) ∈
                Icc (cutParameter p a) (cutParameter p b) := by
            have h0 := le_max_left (cutParameter p a) (i : ℝ)
            have h1 := min_le_left (cutParameter p b) ((i : ℝ) + 1)
            constructor <;> nlinarith only [hpu, ht0, ht1, h0, h1]
          change p.1.2 _ = q.1.2 _
          rw [hc _ hu]
          congr 1
          rw [hmax, hmin]
          ring
    · exfalso
      apply hqu
      rw [hmax, hmin] at hpu
      linarith only [hpu]
    · exfalso
      apply hpu
      rw [hmax, hmin]
      linarith only [hqu]
    · rfl

end AhlbergHoffman.Strict.Roads
