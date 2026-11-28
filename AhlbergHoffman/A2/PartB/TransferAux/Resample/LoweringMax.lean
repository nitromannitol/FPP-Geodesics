/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.LoweringMin
public import AhlbergHoffman.A2.PartB.TransferAux.CodeOrder
public import AhlbergHoffman.A2.PartB.TransferAux.Stabilize

/-! # Lowering eliminates bad limits of the recomputed maximum -/

@[expose] public section

open Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

open AhlbergHoffman.Planar

/-- Old and recomputed code minima force the changed edge onto the
recomputed ray, independently of the output reference prefixes. -/
theorem maximum_update_uses_edge_of_code {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} (hs : s ≤ ω e)
    (hω' : IsMetricConfig (Function.update ω e s)) {v : ℤ × ℤ}
    {h a : ℕ → ℤ × ℤ} {m i : ℕ} (hh : h ∈ rays ω v)
    (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (ha : a ∈ rays (Function.update ω e s) v) (hah : AgreeUpTo a h m)
    (hmin : ∀ b ∈ rays ω v, AgreeUpTo b h m → rayCode b ≤ rayCode h)
    (hamin : ∀ b ∈ rays (Function.update ω e s) v, AgreeUpTo b a m → rayCode b ≤ rayCode a) :
    (a = h ∨ rayCode h < rayCode a) ∧ ∃ l, s(a l, a (l + 1)) = (e : Sym2 (ℤ × ℤ)) := by
  apply extremum_after_update_uses_edge hω hs hh he ha hah
    (fun b c => rayCode c < rayCode b) (fun _ _ hbc => not_lt_of_ge hbc.le)
  · intro b hb hbh
    rcases eq_or_rayCode_lt_of_le hω hb hh (hmin b hb hbh) with heq | hlt
    · exact Or.inl heq
    · exact Or.inr hlt
  · intro b hb hba
    rcases eq_or_rayCode_lt_of_le hω' hb ha (hamin b hb hba) with heq | hlt
    · exact Or.inl heq
    · exact Or.inr hlt

/-- Every limit of the recomputed maximum has the required one-sided end
inequality after a successful lowering on the metric event. -/
theorem lowering_maximum_transfer {ω : Config} (hω : IsMetricConfig ω)
    {e : Edge} {s : NNReal} {t δ : ℝ} (hδ : 0 < δ)
    (hheavy : t < (ω e : ℝ)) (hs : (s : ℝ) < t - δ)
    (hω' : IsMetricConfig (Function.update ω e s)) {v x : ℤ × ℤ}
    {h a E Ex : ℕ → ℤ × ℤ} {m N i : ℕ}
    (hh : h ∈ rays ω v) (ha : a ∈ rays (Function.update ω e s) v)
    (hah : AgreeUpTo a h m)
    (hmin : ∀ b ∈ rays ω v, AgreeUpTo b h m → rayCode b ≤ rayCode h)
    (hamin : ∀ b ∈ rays (Function.update ω e s) v, AgreeUpTo b a m → rayCode b ≤ rayCode a)
    (hE : E ∈ rays (Function.update ω e s) v) (hEx : Ex ∈ rays (Function.update ω e s) x)
    (hExE : Coalesce Ex E) (hcutE : ¬ AgreeUpTo a E m)
    (hmi : m ≤ i) (hNi : N ≤ i)
    (he : s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hcut : ∀ z ∈ geoSet ω v x ∪ geoSet ω x (h N),
      passageTime ω v z < passageTime ω v (h i))
    (hex : ∀ J ≥ N, (passageTime ω x (h N) : ℝ) + passageTime ω (h N) (h J) -
      passageTime ω x (h J) < δ / 2) :
    ∀ k, IsGeodesicPrefixLimit (Function.update ω e s) x a k →
      Coalesce k a ∨ Coalesce k E ∨ EndsCCW E a k := by
  have hsle : s ≤ ω e := by
    exact_mod_cast (hs.trans ((sub_lt_self t hδ).trans hheavy)).le
  have hh' := mem_rays_update_of_edge hω hsle hh he
  obtain ⟨hlower, huse⟩ := maximum_update_uses_edge_of_code hω hsle hω' hh he ha hah hmin hamin
  have hstem := agreeUpTo_of_update_uses_edge hω hsle hω' hh ha he huse
  obtain ⟨q, hq, hqh, ⟨l, hql, hql'⟩, hstab⟩ := eventually_forward_and_coalesce
    hω hδ hheavy hs hω' hh hNi he (fun z hz => hcut z (Or.inr hz)) hex
  intro k hk
  rcases hlower with rfl | hlt
  · exact Or.inl ((eq_of_prefixLimit_of_stabilizes hk hstab) ▸ hqh)
  have hcutH : ¬ AgreeUpTo h E m := by
    intro hagree
    exact hcutE (fun j hj => (hah j hj).trans (hagree j hj))
  have hext : EndsCCW a E h :=
    ((endsCCW_cylinder_iff_rayCode_lt hω' hE hh' ha
      (fun j hj => (hah j hj).symm) hcutH).2 hlt).rotate.rotate
  have hEm : ¬ AgreeUpTo E h (i + 1) := by
    intro hagree
    exact hcutE (fun j hj => (hstem j (by omega)).trans (hagree j (by omega)).symm)
  obtain ⟨p, hp, -⟩ := hω.2.2 v x
  have havoid : ∀ z ∈ p.support, toPlane z ∉ wedgeCurve a h hω' ha hh' hext.left_ne_right := by
    intro z hz
    exact curve_avoids_old_geo hω hsle hω' hh ha he hstem hext.left_ne_right
      (fun z hz => hcut z (Or.inl hz)) z ⟨p, hp, hz⟩
  by_cases hka : Coalesce k a
  · exact Or.inl hka
  have hexclude := prefixLimit_not_between_reverse_of_avoiding_connector hω' ha hh' hE hext hq hqh
    hstem hql' hEm p havoid hk hka
  exact prefixLimit_above_of_not_between hω' ha hE hEx hExE hext hq hqh
    (hql.trans (hstem i (by omega)).symm) hk hexclude

end AhlbergHoffman.A2.PartB.Transfer
