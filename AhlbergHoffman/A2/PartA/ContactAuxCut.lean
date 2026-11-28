/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CompareAuxDiagonal
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.R418.Three.Planar
public import AhlbergHoffman.A2.PartA.ContactAuxDynamics

/-!
# Ordered roots on axial and diagonal cuts

The normal is x, or x+y; the cut of height m is parametrized by (m,j), or (m-j,j).
Among forward rays on a cut, a transition between consecutive coalescence classes selects one
ray per class. The selected rays are disjoint. For diagonal cuts the existing planar subdivision
reduces the crossing argument to the vertical half-plane theorem.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

def contactNormal (diagonal : Bool) (z : ℤ × ℤ) : ℤ :=
  if diagonal then z.1 + z.2 else z.1

def contactCutPoint (diagonal : Bool) (m j : ℤ) : ℤ × ℤ :=
  if diagonal then (m - j, j) else (m, j)

def contactForward (diagonal : Bool) (d : ℤ × ℤ → ℤ × ℤ) (m i : ℤ) : Prop :=
  ∀ k, m ≤ contactNormal diagonal (arrowPath d (contactCutPoint diagonal m i) k)

/-- The ray from i stays forward, and the next forward root j on the cut belongs to a different
coalescence class. -/
def contactCutTransition (diagonal : Bool) (d : ℤ × ℤ → ℤ × ℤ) (m i : ℤ) : Prop :=
  contactForward diagonal d m i ∧ ∃ j : ℤ, i < j ∧ contactForward diagonal d m j ∧
    (∀ k : ℤ, i < k → k < j → ¬ contactForward diagonal d m k) ∧
    ¬ Coalesce (arrowPath d (contactCutPoint diagonal m i))
      (arrowPath d (contactCutPoint diagonal m j))

theorem contactNormal_cutPoint (e : Bool) (m j : ℤ) :
    contactNormal e (contactCutPoint e m j) = m := by
  cases e <;> simp [contactNormal, contactCutPoint]

theorem contactCutPoint_snd (e : Bool) (m j : ℤ) : (contactCutPoint e m j).2 = j := by
  cases e <;> rfl

theorem contactNormal_sub (e : Bool) (x y : ℤ × ℤ) :
    contactNormal e (x - y) = contactNormal e x - contactNormal e y := by
  cases e <;> (simp only [contactNormal, Bool.false_eq_true, ite_false, ite_true,
    Prod.fst_sub, Prod.snd_sub] <;> ring)

theorem contactCutPoint_add (e : Bool) (m i : ℤ) (z : ℤ × ℤ) :
    contactCutPoint e m i + z = contactCutPoint e (m + contactNormal e z) (i + z.2) := by
  cases e
  · rfl
  · apply Prod.ext
    · simp only [contactNormal, contactCutPoint, ite_true, Prod.fst_add]
      omega
    · rfl

theorem arrowPath_coalesce_of_meet {d : ℤ × ℤ → ℤ × ℤ} {x y : ℤ × ℤ}
    {i j : ℕ} (h : arrowPath d x i = arrowPath d y j) :
    Coalesce (arrowPath d x) (arrowPath d y) := by
  refine ⟨i, j, fun k => ?_⟩
  rw [← arrowPath_add, ← arrowPath_add, h]

theorem contactNormal_step_le (e : Bool) {x y : ℤ × ℤ}
    (h : Planar.squareLattice.Adj x y) :
    |contactNormal e y - contactNormal e x| ≤ 1 := by
  rw [Planar.squareLattice_adj_iff] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  all_goals
    cases e <;> simp only [contactNormal, Bool.false_eq_true, ite_false, ite_true,
      h₁, h₂] <;> rw [abs_le] <;> omega

theorem contactNormal_path_le (e : Bool) {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) (k : ℕ) :
    contactNormal e (g k) ≤ contactNormal e (g 0) + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h := (abs_le.mp (contactNormal_step_le e (hg k))).2
      push_cast
      omega

theorem exists_contact_first_hit (e : Bool) {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (ht : Tendsto (fun k => contactNormal e (g k)) atTop atTop)
    {m : ℤ} (hm : contactNormal e (g 0) ≤ m) :
    ∃ k, contactNormal e (g k) = m ∧ ∀ j < k, contactNormal e (g j) < m := by
  classical
  have hex : ∃ k, m ≤ contactNormal e (g k) := (ht.eventually (eventually_ge_atTop m)).exists
  let k := Nat.find hex
  have hk : m ≤ contactNormal e (g k) := Nat.find_spec hex
  have hprev : ∀ j < k, contactNormal e (g j) < m :=
    fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  refine ⟨k, le_antisymm ?_ hk, hprev⟩
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · simpa only [h0] using hm
  · have hj := hprev (k - 1) (by omega)
    have hs := (abs_le.mp (contactNormal_step_le e (hg (k - 1)))).2
    rw [Nat.sub_add_cancel hpos] at hs
    omega

def contactPlanarPath (diagonal : Bool) (g : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ :=
  if diagonal then compareDiagonalPath g else g

theorem contactPlanarPath_adj (e : Bool) {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) (k : ℕ) :
    Planar.squareLattice.Adj (contactPlanarPath e g k) (contactPlanarPath e g (k + 1)) := by
  cases e
  · exact hg k
  · exact compareDiagonalPath_adj hg k

theorem compareDiagonalEdge_fst_nonneg {a b : ℤ × ℤ}
    (ha : 0 ≤ a.1 + a.2) (hb : 0 ≤ b.1 + b.2) {k : ℕ} (hk : k ≤ 8) :
    0 ≤ (compareDiagonalEdge a b k).1 := by
  simp only [compareDiagonalEdge]
  split_ifs
  all_goals
    interval_cases k <;>
      simp only [compareDiagonalEast, compareDiagonalNorth, Prod.fst_add,
        compareDiagonal, Nat.reduceSub] <;> omega

theorem contactPlanarPath_forward (e : Bool) {g : ℕ → ℤ × ℤ}
    (hf : ∀ k, 0 ≤ contactNormal e (g k)) (k : ℕ) :
    0 ≤ (contactPlanarPath e g k).1 := by
  cases e
  · exact hf k
  · exact compareDiagonalEdge_fst_nonneg (hf (k / 8)) (hf (k / 8 + 1))
      (Nat.mod_lt k (by omega)).le

theorem contactPlanarPath_tendsto (e : Bool) {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (ht : Tendsto (fun k => contactNormal e (g k)) atTop atTop) :
    Tendsto (fun k => (contactPlanarPath e g k).1) atTop atTop := by
  cases e
  · exact ht
  · apply compareDiagonalPath_tendsto hg
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (max 0 M))] with k hk
    change M ≤ 4 * ((g k).1 + (g k).2)
    change max 0 M ≤ (g k).1 + (g k).2 at hk
    omega

theorem contactPlanarPath_meet (e : Bool) {g h : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1)))
    (hh : ∀ k, Planar.squareLattice.Adj (h k) (h (k + 1))) {i j : ℕ}
    (he : contactPlanarPath e g i = contactPlanarPath e h j) : ∃ k l, g k = h l := by
  cases e
  · exact ⟨i, j, he⟩
  · obtain ⟨k, l, -, -, hkl⟩ := compareDiagonalPath_meet hg hh he
    exact ⟨k, l, hkl⟩

theorem contactPlanarPath_zero (e : Bool) {g : ℕ → ℤ × ℤ}
    (hg : ∀ k, Planar.squareLattice.Adj (g k) (g (k + 1))) {i : ℤ}
    (h0 : g 0 = contactCutPoint e 0 i) :
    contactPlanarPath e g 0 = (0, (if e then 8 else 1) * i) := by
  cases e
  · simpa only [contactPlanarPath, contactCutPoint, Bool.false_eq_true, ite_false,
      one_mul] using h0
  · change compareDiagonalPath g 0 = _
    rw [compareDiagonalPath_zero hg, h0]
    simp [contactCutPoint, compareDiagonal]
    ring

/-- Coalescence classes of forward rays are intervals in the starting order on the cut. -/
theorem coalesce_between_contact_forward (e : Bool) {d : ℤ × ℤ → ℤ × ℤ}
    (hNN : ∀ x, Planar.squareLattice.Adj x (x + d x))
    (ht : ∀ x, Tendsto (fun k => contactNormal e (arrowPath d x k)) atTop atTop)
    {a b c : ℤ} (hab : a < b) (hbc : b < c)
    (ha : contactForward e d 0 a) (hb : contactForward e d 0 b)
    (hc : contactForward e d 0 c)
    (hac : Coalesce (arrowPath d (contactCutPoint e 0 a))
      (arrowPath d (contactCutPoint e 0 c))) :
    Coalesce (arrowPath d (contactCutPoint e 0 b))
      (arrowPath d (contactCutPoint e 0 a)) := by
  have hadj (x : ℤ × ℤ) (k : ℕ) :
      Planar.squareLattice.Adj (arrowPath d x k) (arrowPath d x (k + 1)) := by
    rw [arrowPath_succ]
    exact hNN _
  have hp (x : ℤ × ℤ) := contactPlanarPath_adj e (hadj x)
  have hzero (i : ℤ) := contactPlanarPath_zero e (hadj (contactCutPoint e 0 i))
    (arrowPath_zero d _)
  have hm : ∃ i j,
      contactPlanarPath e (arrowPath d (contactCutPoint e 0 a)) i =
      contactPlanarPath e (arrowPath d (contactCutPoint e 0 c)) j := by
    cases e
    · obtain ⟨i, j, h⟩ := hac
      exact ⟨i, j, by simpa only [contactPlanarPath, Bool.false_eq_true, ite_false,
        Nat.add_zero] using h 0⟩
    · obtain ⟨i, j, h⟩ := compareDiagonalPath_coalesce hac
      exact ⟨i, j, by simpa only [contactPlanarPath, ite_true, Nat.add_zero] using h 0⟩
  obtain ⟨i, j, hij⟩ := hm
  have hepos : (0 : ℤ) < if e then 8 else 1 := by cases e <;> norm_num
  obtain ⟨k, hk⟩ := R418.Three.exists_meet_of_between
    (hp _) (hp _) (hp _) (hzero a) (hzero b) (hzero c)
    (mul_lt_mul_of_pos_left hab hepos) (mul_lt_mul_of_pos_left hbc hepos)
    (contactPlanarPath_forward e ha) (contactPlanarPath_forward e hb)
    (contactPlanarPath_forward e hc)
    (contactPlanarPath_tendsto e (hadj _) (ht _)) hij
  rcases hk with ⟨l, -, hkl⟩ | ⟨l, -, hkl⟩
  · obtain ⟨u, v, huv⟩ := contactPlanarPath_meet e (hadj _) (hadj _) hkl
    exact arrowPath_coalesce_of_meet huv
  · obtain ⟨u, v, huv⟩ := contactPlanarPath_meet e (hadj _) (hadj _) hkl
    exact coalesce_trans (arrowPath_coalesce_of_meet huv) (coalesce_symmetric hac)

theorem disjoint_contactCutTransitions (e : Bool) {d : ℤ × ℤ → ℤ × ℤ}
    (hNN : ∀ x, Planar.squareLattice.Adj x (x + d x))
    (ht : ∀ x, Tendsto (fun k => contactNormal e (arrowPath d x k)) atTop atTop)
    {a b : ℤ} (ha : contactCutTransition e d 0 a) (hb : contactCutTransition e d 0 b)
    (hne : a ≠ b) : ∀ i j, arrowPath d (contactCutPoint e 0 a) i ≠
      arrowPath d (contactCutPoint e 0 b) j := by
  suffices hmain : ∀ a b : ℤ, a < b → contactCutTransition e d 0 a →
      contactCutTransition e d 0 b → ¬ Coalesce (arrowPath d (contactCutPoint e 0 a))
        (arrowPath d (contactCutPoint e 0 b)) by
    intro i j hij
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hmain a b hab ha hb (arrowPath_coalesce_of_meet hij)
    · exact hmain b a hba hb ha (arrowPath_coalesce_of_meet hij.symm)
  intro a b hab ha hb hcoal
  obtain ⟨haF, c, hac, hcF, hgap, hnot⟩ := ha
  have hcb : c ≤ b := by
    by_contra h
    exact hgap b hab (lt_of_not_ge h) hb.1
  rcases hcb.lt_or_eq with hcb | rfl
  · have hca := coalesce_between_contact_forward e hNN ht hac hcb haF hcF hb.1 hcoal
    exact hnot (coalesce_symmetric hca)
  · exact hnot hcoal

theorem exists_contactCutTransition (e : Bool) {d : ℤ × ℤ → ℤ × ℤ}
    {a b : ℤ} (hab : a < b) (ha : contactForward e d 0 a) (hb : contactForward e d 0 b)
    (hnot : ¬ Coalesce (arrowPath d (contactCutPoint e 0 a))
      (arrowPath d (contactCutPoint e 0 b))) :
    ∃ i : ℤ, a ≤ i ∧ i < b ∧ contactCutTransition e d 0 i := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ a b : ℤ, (b - a).toNat = N → a < b →
      contactForward e d 0 a → contactForward e d 0 b →
      ¬ Coalesce (arrowPath d (contactCutPoint e 0 a))
        (arrowPath d (contactCutPoint e 0 b)) →
      ∃ i : ℤ, a ≤ i ∧ i < b ∧ contactCutTransition e d 0 i by
    exact hmain _ a b rfl hab ha hb hnot
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro a b hN hab ha hb hnot
      by_cases hmid : ∃ c : ℤ, a < c ∧ c < b ∧ contactForward e d 0 c
      · obtain ⟨c, hac, hcb, hc⟩ := hmid
        by_cases hacoal : Coalesce (arrowPath d (contactCutPoint e 0 a))
            (arrowPath d (contactCutPoint e 0 c))
        · have hcbnot : ¬ Coalesce (arrowPath d (contactCutPoint e 0 c))
              (arrowPath d (contactCutPoint e 0 b)) :=
            fun h => hnot (coalesce_trans hacoal h)
          obtain ⟨i, hci, hib, hi⟩ := ih (b - c).toNat (by omega) c b rfl hcb hc hb hcbnot
          exact ⟨i, by omega, hib, hi⟩
        · obtain ⟨i, hai, hic, hi⟩ := ih (c - a).toNat (by omega) a c rfl hac ha hc hacoal
          exact ⟨i, hai, by omega, hi⟩
      · refine ⟨a, le_rfl, hab, ha, b, hab, hb, ?_, hnot⟩
        intro c hac hcb hc
        exact hmid ⟨c, hac, hcb, hc⟩

end AhlbergHoffman.A2.PartA
