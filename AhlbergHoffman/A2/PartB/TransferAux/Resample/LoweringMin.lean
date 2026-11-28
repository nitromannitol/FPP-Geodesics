/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order
public import AhlbergHoffman.A2.PartB.TransferAux.CodeOrder
public import AhlbergHoffman.A2.PartB.TransferAux.Stabilize

/-!
# Lowering an eligible edge eliminates every bad limit of the new minimum

Only the cut reference and its coalescing representative at the new root
are needed. The sector boundaries play no role in this deterministic step.
-/

@[expose] public section

open Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

open AhlbergHoffman.Planar

theorem eq_or_rayCode_lt_of_le {ω : Config} (hω : IsMetricConfig ω)
    {v : ℤ × ℤ} {a b : ℕ → ℤ × ℤ} (ha : a ∈ rays ω v) (hb : b ∈ rays ω v)
    (hle : rayCode a ≤ rayCode b) : a = b ∨ rayCode a < rayCode b := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inr hlt
  · exact Or.inl (eq_of_rayCode_eq (Glue.isRay_planar hω.1 ha.2).adj
      (Glue.isRay_planar hω.1 hb.2).adj (ha.1.trans hb.1.symm) heq)

/-- Old and recomputed code minima force the changed edge onto the
recomputed ray, independently of the output reference prefixes. -/
theorem minimum_update_uses_edge_of_code {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} (hs : s ≤ ω e)
    (hω' : IsMetricConfig (Function.update ω e s)) {v : ℤ × ℤ}
    {h a : ℕ → ℤ × ℤ} {m i : ℕ} (hh : h ∈ rays ω v)
    (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (ha : a ∈ rays (Function.update ω e s) v) (hah : AgreeUpTo a h m)
    (hmin : ∀ b ∈ rays ω v, AgreeUpTo b h m → rayCode h ≤ rayCode b)
    (hamin : ∀ b ∈ rays (Function.update ω e s) v, AgreeUpTo b a m → rayCode a ≤ rayCode b) :
    (a = h ∨ rayCode a < rayCode h) ∧ ∃ l, s(a l, a (l + 1)) = (e : Sym2 (ℤ × ℤ)) := by
  apply extremum_after_update_uses_edge hω hs hh he ha hah
    (fun b c => rayCode b < rayCode c) (fun _ _ hbc => not_lt_of_ge hbc.le)
  · intro b hb hbh
    rcases eq_or_rayCode_lt_of_le hω hh hb (hmin b hb hbh) with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr hlt
  · intro b hb hba
    rcases eq_or_rayCode_lt_of_le hω' ha hb (hamin b hb hba) with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr hlt

theorem eq_of_prefixLimit_of_stabilizes {ω : Config} {x : ℤ × ℤ}
    {h q k : ℕ → ℤ × ℤ} (hk : IsGeodesicPrefixLimit ω x h k)
    (hstab : ∀ m, ∀ᶠ J in atTop, ∀ p : grid.Walk x (h J), IsGeodesic ω p →
      m < p.length ∧ ∀ j ≤ m, p.getVert j = q j) : k = q := by
  funext j
  obtain ⟨J, ⟨p, hp, -, hagree⟩, hJ⟩ := ((hk j).and_eventually (hstab j)).exists
  exact (hagree j le_rfl).symm.trans ((hJ p hp).2 j le_rfl)

/-- Every limit of the recomputed minimum has the required one-sided end
inequality after a successful lowering on the metric event. -/
theorem lowering_minimum_transfer {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} {t δ : ℝ} (hδ : 0 < δ)
    (hheavy : t < (ω e : ℝ)) (hs : (s : ℝ) < t - δ)
    (hω' : IsMetricConfig (Function.update ω e s)) {v x : ℤ × ℤ}
    {h a E Ex : ℕ → ℤ × ℤ} {m N i : ℕ}
    (hh : h ∈ rays ω v) (ha : a ∈ rays (Function.update ω e s) v)
    (hah : AgreeUpTo a h m)
    (hmin : ∀ b ∈ rays ω v, AgreeUpTo b h m → rayCode h ≤ rayCode b)
    (hamin : ∀ b ∈ rays (Function.update ω e s) v, AgreeUpTo b a m → rayCode a ≤ rayCode b)
    (hE : E ∈ rays (Function.update ω e s) v) (hEx : Ex ∈ rays (Function.update ω e s) x)
    (hExE : Coalesce Ex E) (hcutE : ¬ AgreeUpTo a E m)
    (hmi : m ≤ i) (hNi : N ≤ i)
    (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hcut : ∀ z ∈ geoSet ω v x ∪ geoSet ω x (h N),
      passageTime ω v z < passageTime ω v (h i))
    (hex : ∀ J ≥ N, (passageTime ω x (h N) : ℝ) + passageTime ω (h N) (h J) -
      passageTime ω x (h J) < δ / 2) :
    ∀ k, IsGeodesicPrefixLimit (Function.update ω e s) x a k →
      Coalesce k a ∨ Coalesce k E ∨ EndsCCW E k a := by
  have hsle : s ≤ ω e := by
    exact_mod_cast (hs.trans ((sub_lt_self t hδ).trans hheavy)).le
  have hh' := mem_rays_update_of_edge hω hsle hh he
  obtain ⟨hlower, huse⟩ := minimum_update_uses_edge_of_code hω hsle hω' hh he ha hah hmin hamin
  have hstem := agreeUpTo_of_update_uses_edge hω hsle hω' hh ha he huse
  obtain ⟨q, hq, hqh, ⟨l, hql, hql'⟩, hstab⟩ := eventually_forward_and_coalesce
    hω hδ hheavy hs hω' hh hNi he (fun z hz => hcut z (Or.inr hz)) hex
  intro k hk
  rcases hlower with rfl | hlt
  · exact Or.inl ((eq_of_prefixLimit_of_stabilizes hk hstab) ▸ hqh)
  have hext : EndsCCW h E a :=
    ((endsCCW_cylinder_iff_rayCode_lt hω' hE ha hh' hah hcutE).2 hlt).rotate.rotate
  have hEm : ¬ AgreeUpTo E a (i + 1) := by
    intro hagree
    exact hcutE (fun j hj => (hagree j (by omega)).symm)
  obtain ⟨p, hp, -⟩ := hω.2.2 v x
  have havoid : ∀ z ∈ p.support, toPlane z ∉ wedgeCurve a h hω' ha hh' hext.left_ne_right.symm := by
    intro z hz
    exact curve_avoids_old_geo hω hsle hω' hh ha he hstem hext.left_ne_right.symm
      (fun z hz => hcut z (Or.inl hz)) z ⟨p, hp, hz⟩
  by_cases hka : Coalesce k a
  · exact Or.inl hka
  have hexclude := prefixLimit_not_between_of_avoiding_connector hω' ha hh' hE hext hq hqh
    hstem hql' hEm p havoid hk hka
  exact prefixLimit_below_of_not_between hω' ha hE hEx hExE hext hq hqh
    (hql.trans (hstem i (by omega)).symm) hk hexclude

end AhlbergHoffman.A2.PartB.Transfer
