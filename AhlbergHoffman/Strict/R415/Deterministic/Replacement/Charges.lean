/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Witnesses
public import AhlbergHoffman.Strict.R415.Deterministic.Replacement.Blocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # Stationary charges of the replacement rule, pathwise

For plain flags/tests `F Um Up : ℤ → Prop`, primary normalized costs `Z : ℤ → ℝ`,
replacement costs `C : ℤ → ℤ → ℝ` (the cost of the replacement of the accepted cluster
`[a, b]`) and absolute spare period costs `V : ℤ → ℝ`, this file defines

* `outputCharge i`: the retained primary cost of slot `i` (zero if `i` is covered) plus
  the cost of the replacement rooted at `i` (`rootReplacementCost`);
* `spareRootCharge a`: the spare costs sent from covered slots to their unique root.

It proves, with no measure:

* the whole-block identity: on every accepted block the output charges sum to the
  replacement cost, on an uncovered slot the charge is the primary cost
  (`sum_outputCharge_accepted`);
* the pathwise charge decomposition (`outputCharge_le_decomposition`)
  `outputCharge i ≤ clip_M(Z i) + M·O_i + Z_i⁺ F_i (1 - O_i) + 2K·F_i + spareRootCharge i`,
  whose expectation is exactly the right side of the expected-charge bound once the world
  space supplies first moments, flag/test probabilities and independence;
* the pathwise witness bounds behind the probability estimates:
  `covered_indicator_le_sum`, `uncovered_flag_indicator_le`;
* locality (13B flags, 10B tests, `C(i, ·)` on `[i, i+8B]`) and translation covariance.

The sample space `Ω` does not appear (a consumer instantiates `F := fun j => F j ω` etc.),
and no measurability or integrability statement is made.
-/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace AhlbergHoffman.Strict.R415.Deterministic.Replacement

/-! ### Retained primary costs -/

/-- (flags:eq6) The retained cost of a slot is at most its clipped value `clip_M z =
max (-M) (min z M)` (this is `P8.clip M M z` by `rfl`), plus `M` on covered slots, plus
the part above `M` on uncovered slots. No independence of cost and coverage is used. -/
theorem retained_cost_le (z M : ℝ) (hM : 0 ≤ M) (covered : Prop) [Decidable covered] :
    (if covered then 0 else z) ≤ max (-M) (min z M) + (if covered then M else 0) +
      (if M < z ∧ ¬covered then max z 0 else 0) := by
  by_cases hc : covered
  · simp only [hc, ite_true, not_true_eq_false, and_false, ite_false, add_zero]
    have hh := le_max_left (-M) (min z M)
    linarith only [hh]
  · by_cases hz : M < z
    · have hz0 : 0 ≤ z := hM.trans hz.le
      simp only [hc, hz, ite_false, not_false_eq_true, and_self, ite_true, max_eq_left hz0,
        min_eq_right hz.le, max_eq_right (by linarith only [hM] : -M ≤ M), add_zero]
      linarith only [hM]
    · simp only [hc, hz, ite_false, false_and, add_zero]
      rw [min_eq_left (le_of_not_gt hz)]
      exact le_max_right _ _

/-- The spare portion of a replacement, from parameter `a-B+T` to `b+B+1-T`, has
nonnegative length and stays inside the replaced slots, for `1 ≤ T < B` (Im:513–517). -/
theorem replacement_marked_cut_bounds {a b B T : ℤ} (hab : a ≤ b) (hT : 1 ≤ T)
    (hBT : T < B) :
    a - B ≤ a - B + T ∧ a - B + T ≤ b + B + 1 - T ∧ b + B + 1 - T ≤ b + B := by
  omega

/-! ### Spare masses sent to roots -/

/-- The spare cost `V i` of slot `i` if `i` is covered from the root `a`, else `0`. -/
def spareMass (F Um Up : ℤ → Prop) (V : ℤ → ℝ) (G L B a i : ℤ) : ℝ :=
  if CoversFrom F Um Up G L B a i then V i else 0

/-- The total spare cost received by the root `a` from the slots it covers. -/
def spareRootCharge (F Um Up : ℤ → Prop) (V : ℤ → ℝ) (G L B a : ℤ) : ℝ :=
  ∑ d ∈ Finset.Icc (-(L + B)) (L + B), spareMass F Um Up V G L B a (a + d)

theorem spareMass_nonneg (F Um Up : ℤ → Prop) {V : ℤ → ℝ} (hV : ∀ j, 0 ≤ V j)
    (G L B a i : ℤ) : 0 ≤ spareMass F Um Up V G L B a i := by
  unfold spareMass
  split
  · exact hV i
  · exact le_rfl

theorem spareRootCharge_nonneg (F Um Up : ℤ → Prop) {V : ℤ → ℝ} (hV : ∀ j, 0 ≤ V j)
    (G L B a : ℤ) : 0 ≤ spareRootCharge F Um Up V G L B a :=
  Finset.sum_nonneg (fun d _ => spareMass_nonneg F Um Up hV G L B a (a + d))

/-- The spare costs of a whole accepted interval are received by its root. -/
theorem spare_sum_le_rootCharge (F Um Up : ℤ → Prop) {V : ℤ → ℝ} (hV : ∀ j, 0 ≤ V j)
    {G L B a b : ℤ} (hL : 0 ≤ L) (hab : AcceptedCluster F Um Up G L B a b) :
    (∑ j ∈ Finset.Icc (a - B) (b + B), V j) ≤ spareRootCharge F Um Up V G L B a := by
  unfold spareRootCharge
  apply Finset.sum_le_sum_of_injOn (fun j => j - a)
  · intro j _ k _ he
    have hh := congrArg (fun t : ℤ => t + a) he
    simpa only [sub_add_cancel] using hh
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    have hj' := Finset.mem_Icc.mp hj
    have hlen := hab.1.2.1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    have hcov : CoversFrom F Um Up G L B a j :=
      ⟨b, ⟨hab.1.1, by have := hab.1.2.1; omega⟩, hab, Finset.mem_Icc.mp hj⟩
    simp only [show a + (j - a) = j by omega, spareMass, ite_eq_left hcov, le_refl]
  · intro d _ _
    exact spareMass_nonneg F Um Up hV G L B a (a + d)

/-! ### The replacement cost assigned to the leftmost flag -/

/-- The cost `C a b` of the accepted cluster rooted at `a`, or `0` if there is none. -/
def rootReplacementCost (F Um Up : ℤ → Prop) (C : ℤ → ℤ → ℝ) (G L B a : ℤ) : ℝ :=
  ∑ b ∈ Finset.Icc a (a + L), if AcceptedCluster F Um Up G L B a b then C a b else 0

theorem rootReplacementCost_eq_of_accepted (F Um Up : ℤ → Prop) (C : ℤ → ℤ → ℝ)
    {G L B a b : ℤ} (hab : AcceptedCluster F Um Up G L B a b) :
    rootReplacementCost F Um Up C G L B a = C a b := by
  have hb : b ∈ Finset.Icc a (a + L) :=
    Finset.mem_Icc.mpr ⟨hab.1.1, by have := hab.1.2.1; omega⟩
  rw [rootReplacementCost, Finset.sum_eq_single b]
  · exact ite_eq_left hab
  · intro d _ hdb
    apply ite_eq_right
    intro had
    exact hdb (shortCluster_endpoints_unique had.1 hab.1 rfl)
  · exact fun hh => (hh hb).elim

theorem rootReplacementCost_eq_zero (F Um Up : ℤ → Prop) (C : ℤ → ℤ → ℝ) {G L B a : ℤ}
    (h : ∀ b, ¬AcceptedCluster F Um Up G L B a b) :
    rootReplacementCost F Um Up C G L B a = 0 :=
  Finset.sum_eq_zero (fun b _ => ite_eq_right (h b))

/-- (flags:eq3 charged to the root) From the physical bound
`|C(a,b)| ≤ 2K + ∑_{I(a,b)} V`, the root cost is at most `2K·1[F a] + spareRootCharge a`. -/
theorem abs_rootReplacementCost_le (F Um Up : ℤ → Prop) (C : ℤ → ℤ → ℝ) {V : ℤ → ℝ}
    (hV : ∀ j, 0 ≤ V j) {G L B a : ℤ} (hL : 0 ≤ L) {K : ℝ} (hK : 0 ≤ K)
    (hcost : ∀ b, AcceptedCluster F Um Up G L B a b →
      |C a b| ≤ 2 * K + ∑ j ∈ Finset.Icc (a - B) (b + B), V j) :
    |rootReplacementCost F Um Up C G L B a| ≤ (if F a then 2 * K else 0) +
      spareRootCharge F Um Up V G L B a := by
  by_cases hr : ∃ b, AcceptedCluster F Um Up G L B a b
  · obtain ⟨b, hab⟩ := hr
    rw [rootReplacementCost_eq_of_accepted F Um Up C hab, ite_eq_left hab.1.2.2.1]
    exact (hcost b hab).trans (add_le_add le_rfl (spare_sum_le_rootCharge F Um Up hV hL hab))
  · rw [rootReplacementCost_eq_zero F Um Up C (fun b hab => hr ⟨b, hab⟩), abs_zero]
    apply add_nonneg
    · split <;> linarith only [hK]
    · exact spareRootCharge_nonneg F Um Up hV G L B a

theorem rootReplacementCost_zero_of_uncovered (F Um Up : ℤ → Prop) (C : ℤ → ℤ → ℝ)
    {G L B i : ℤ} (hB : 0 ≤ B) (hi : ¬Covered F Um Up G L B i) :
    rootReplacementCost F Um Up C G L B i = 0 := by
  apply rootReplacementCost_eq_zero
  intro b hab
  apply hi
  exact (covered_iff_exists_accepted _ _ _ _ _ _ _).mpr
    ⟨i, b, hab, ⟨by omega, by have := hab.1.1; omega⟩⟩

theorem rootReplacementCost_zero_inside_other (F Um Up : ℤ → Prop) (C : ℤ → ℤ → ℝ)
    {G L B a b i : ℤ} (hG : 2 * B ≤ G) (hB : 0 ≤ B)
    (hab : AcceptedCluster F Um Up G L B a b)
    (hi : i ∈ replacementInterval B a b) (hia : i ≠ a) :
    rootReplacementCost F Um Up C G L B i = 0 := by
  apply rootReplacementCost_eq_zero
  intro d hid
  have hi' : i ∈ replacementInterval B i d := ⟨by omega, by have := hid.1.1; omega⟩
  have he := accepted_containing_unique hG hid hab hi' hi
  exact hia (congrArg Prod.fst he)

/-! ### Output charges and the whole-block identity -/

/-- The stationary output charge `Z^out_i`: retained primary cost plus the replacement
cost rooted at `i`. -/
def outputCharge (F Um Up : ℤ → Prop) (Z : ℤ → ℝ) (C : ℤ → ℤ → ℝ) (G L B i : ℤ) : ℝ :=
  (if Covered F Um Up G L B i then 0 else Z i) + rootReplacementCost F Um Up C G L B i

theorem outputCharge_uncovered (F Um Up : ℤ → Prop) (Z : ℤ → ℝ) (C : ℤ → ℤ → ℝ)
    {G L B i : ℤ} (hB : 0 ≤ B) (hi : ¬Covered F Um Up G L B i) :
    outputCharge F Um Up Z C G L B i = Z i := by
  rw [outputCharge, ite_eq_right hi, rootReplacementCost_zero_of_uncovered F Um Up C hB hi,
    add_zero]

/-- On an accepted block the output charges sum to the replacement cost. -/
theorem sum_outputCharge_accepted (F Um Up : ℤ → Prop) (Z : ℤ → ℝ) (C : ℤ → ℤ → ℝ)
    {G L B a b : ℤ} (hG : 2 * B ≤ G) (hB : 0 ≤ B)
    (hab : AcceptedCluster F Um Up G L B a b) :
    (∑ i ∈ Finset.Ico (a - B) (b + B + 1), outputCharge F Um Up Z C G L B i) = C a b := by
  have hmem : a ∈ Finset.Ico (a - B) (b + B + 1) := Finset.mem_Ico.mpr
    ⟨by omega, by have := hab.1.1; omega⟩
  rw [Finset.sum_eq_single a]
  · have ha : a ∈ replacementInterval B a b := ⟨by omega, by have := hab.1.1; omega⟩
    have hc := (covered_iff_exists_accepted _ _ _ _ _ _ _).mpr ⟨a, b, hab, ha⟩
    rw [outputCharge, ite_eq_left hc, zero_add, rootReplacementCost_eq_of_accepted F Um Up C hab]
  · intro i hi hia
    have hi' : i ∈ replacementInterval B a b :=
      ⟨(Finset.mem_Ico.mp hi).1, by have := (Finset.mem_Ico.mp hi).2; omega⟩
    have hc := (covered_iff_exists_accepted _ _ _ _ _ _ _).mpr ⟨a, b, hab, hi'⟩
    rw [outputCharge, ite_eq_left hc, zero_add]
    exact rootReplacementCost_zero_inside_other F Um Up C hG hB hab hi' hia
  · exact fun hh => (hh hmem).elim

/-! ### Pathwise witness bounds and the charge decomposition -/

/-- (flags:eq4, pathwise) `O_i ≤ ∑_{a ∈ [i-L-B, i+B]} F_a`. -/
theorem covered_indicator_le_sum (F Um Up : ℤ → Prop) (G L B i : ℤ) :
    (if Covered F Um Up G L B i then (1 : ℝ) else 0) ≤
      ∑ a ∈ Finset.Icc (i - L - B) (i + B), if F a then (1 : ℝ) else 0 := by
  have hnn : ∀ a ∈ Finset.Icc (i - L - B) (i + B), (0 : ℝ) ≤ if F a then 1 else 0 :=
    fun a _ => by split <;> norm_num
  by_cases hi : Covered F Um Up G L B i
  · obtain ⟨a, ha, hFa⟩ := covered_has_nearby_flag hi
    rw [ite_eq_left hi]
    have hle := Finset.single_le_sum hnn (Finset.mem_Icc.mpr ha)
    simpa only [ite_eq_left hFa] using hle
  · rw [ite_eq_right hi]
    exact Finset.sum_nonneg hnn

/-- Pathwise, an uncovered flag is dominated by the sum of its
deterministic witness indicators: remote flags in the annulus, failed incoming tests in
`[i-L-B, i-B]` and failed outgoing tests in `[i+B, i+L+B]`. For `R < B` every indicator
on the right is indexed more than `R` away from `i`. -/
theorem uncovered_flag_indicator_le {F Um Up : ℤ → Prop} {G R L B i : ℤ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hL : 2 * R ≤ L) :
    (if F i ∧ ¬Covered F Um Up G L B i then (1 : ℝ) else 0) ≤
      (∑ j ∈ remoteIndices R G i, if F j then (1 : ℝ) else 0) +
      (∑ j ∈ Finset.Icc (i - L - B) (i - B), if Um j then (0 : ℝ) else 1) +
      (∑ j ∈ Finset.Icc (i + B) (i + L + B), if Up j then (0 : ℝ) else 1) := by
  have h1 : ∀ j ∈ remoteIndices R G i, (0 : ℝ) ≤ if F j then 1 else 0 :=
    fun j _ => by split <;> norm_num
  have h2 : ∀ j ∈ Finset.Icc (i - L - B) (i - B), (0 : ℝ) ≤ if Um j then 0 else 1 :=
    fun j _ => by split <;> norm_num
  have h3 : ∀ j ∈ Finset.Icc (i + B) (i + L + B), (0 : ℝ) ≤ if Up j then 0 else 1 :=
    fun j _ => by split <;> norm_num
  have s1 := Finset.sum_nonneg h1
  have s2 := Finset.sum_nonneg h2
  have s3 := Finset.sum_nonneg h3
  by_cases hc : F i ∧ ¬Covered F Um Up G L B i
  · rw [ite_eq_left hc]
    rcases uncovered_flag_witness hR hB hL hc.1 hc.2 with h | h | h
    · obtain ⟨j, hj, hj', hFj⟩ := h
      have hle := Finset.single_le_sum h1 ((mem_remoteIndices hR).mpr ⟨hj, hj'⟩)
      rw [ite_eq_left hFj] at hle
      linarith only [hle, s2, s3]
    · obtain ⟨j, hj, hUj⟩ := h
      have hle := Finset.single_le_sum h2 (Finset.mem_Icc.mpr hj)
      rw [ite_eq_right hUj] at hle
      linarith only [hle, s1, s3]
    · obtain ⟨j, hj, hUj⟩ := h
      have hle := Finset.single_le_sum h3 (Finset.mem_Icc.mpr hj)
      rw [ite_eq_right hUj] at hle
      linarith only [hle, s1, s2]
  · rw [ite_eq_right hc]
    linarith only [s1, s2, s3]

/-- The pathwise charge decomposition behind eq. (flags:eq8): with `F i ↔ M < Z i`,
`0 ≤ M`, `0 ≤ K`, nonnegative spare costs and the physical replacement bound
`|C(i,b)| ≤ 2K + ∑_{I(i,b)} V` for clusters rooted at `i`,
`outputCharge i ≤ clip_M (Z i) + M·O_i + (Z i)⁺·1[F i ∧ ¬O_i] + (2K·1[F i] + spareRootCharge i)`.
Taking expectations term by term gives exactly the right side of (flags:eq8)
(Im:576–608). -/
theorem outputCharge_le_decomposition (F Um Up : ℤ → Prop) (Z : ℤ → ℝ) (C : ℤ → ℤ → ℝ)
    {V : ℤ → ℝ} (hV : ∀ j, 0 ≤ V j) {G L B i : ℤ} (hL : 0 ≤ L) {M K : ℝ} (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hFdef : F i ↔ M < Z i)
    (hcost : ∀ b, AcceptedCluster F Um Up G L B i b →
      |C i b| ≤ 2 * K + ∑ j ∈ Finset.Icc (i - B) (b + B), V j) :
    outputCharge F Um Up Z C G L B i ≤
      max (-M) (min (Z i) M) + (if Covered F Um Up G L B i then M else 0) +
        (if F i ∧ ¬Covered F Um Up G L B i then max (Z i) 0 else 0) +
        ((if F i then 2 * K else 0) + spareRootCharge F Um Up V G L B i) := by
  have hret := retained_cost_le (Z i) M hM (Covered F Um Up G L B i)
  have hflag : (if M < Z i ∧ ¬Covered F Um Up G L B i then max (Z i) 0 else 0) =
      (if F i ∧ ¬Covered F Um Up G L B i then max (Z i) 0 else 0) := by
    simp only [hFdef]
  rw [hflag] at hret
  have hroot := (le_abs_self _).trans (abs_rootReplacementCost_le F Um Up C hV hL hK hcost)
  unfold outputCharge
  linarith only [hret, hroot]

/-! ### Locality -/

/-! ### Translation covariance -/

theorem rootReplacementCost_translate (F Um Up : ℤ → Prop) (C : ℤ → ℤ → ℝ)
    (G L B a k : ℤ) :
    rootReplacementCost (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k))
        (fun a b => C (a + k) (b + k)) G L B a =
      rootReplacementCost F Um Up C G L B (a + k) := by
  unfold rootReplacementCost
  apply Finset.sum_bij (fun b _ => b + k)
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro b _ c _ he
    omega
  · intro c hc
    have hc' := Finset.mem_Icc.mp hc
    exact ⟨c - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro b _
    simp only [acceptedCluster_translate]

/-- Exact translation covariance of the output charge. -/
theorem outputCharge_translate (F Um Up : ℤ → Prop) (Z : ℤ → ℝ) (C : ℤ → ℤ → ℝ)
    (G L B i k : ℤ) :
    outputCharge (fun j => F (j + k)) (fun j => Um (j + k)) (fun j => Up (j + k))
        (fun j => Z (j + k)) (fun a b => C (a + k) (b + k)) G L B i =
      outputCharge F Um Up Z C G L B (i + k) := by
  unfold outputCharge
  rw [rootReplacementCost_translate]
  simp only [covered_translate]

end AhlbergHoffman.Strict.R415.Deterministic.Replacement
