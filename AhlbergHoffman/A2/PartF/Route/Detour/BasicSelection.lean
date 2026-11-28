/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour

/-!
# Measurability and size of the output selection

Countable coordinate tests give measurability. First
and last visits are unique; the selected edges are an image of their index interval.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace DetourAux

theorem measurable_coordinate_test {qo : Config → ℤ → Vertex} (hqo : Measurable qo)
    (i : ℤ) (T : Set Vertex) : MeasurableSet {ω | qo ω i ∈ T} :=
  (Set.to_countable T).measurableSet.preimage ((measurable_pi_apply i).comp hqo)

theorem measurable_edge_test {qo : Config → ℤ → Vertex} (hqo : Measurable qo)
    (i : ℤ) (e : Edge) : MeasurableSet {ω | s(qo ω i, qo ω (i + 1)) = (e : Sym2 Vertex)} := by
  exact (Set.to_countable {p : Vertex × Vertex | s(p.1, p.2) = (e : Sym2 Vertex)}).measurableSet.preimage
    (((measurable_pi_apply i).comp hqo).prodMk ((measurable_pi_apply (i + 1)).comp hqo))

end DetourAux

theorem Route.F420 : Stmt.F420 := by
  classical
  intro L hL Ωm B₂ hΩm hB₂ qo hqo S hS
  constructor
  · intro n e
    rw [hS n e]
    have hle (i : ℤ) : MeasurableSet {ω | max |(qo ω i).1| |(qo ω i).2| ≤ ((2 * n : ℕ) : ℤ)} :=
      DetourAux.measurable_coordinate_test hqo i {v | max |v.1| |v.2| ≤ ((2 * n : ℕ) : ℤ)}
    have hlt (i : ℤ) : MeasurableSet {ω | ((2 * n : ℕ) : ℤ) < max |(qo ω i).1| |(qo ω i).2|} :=
      DetourAux.measurable_coordinate_test hqo i {v | ((2 * n : ℕ) : ℤ) < max |v.1| |v.2|}
    simp only [ofPred_and, ofPred_exists, ofPred_forall]
    refine hΩm.inter (hB₂.inter (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_))
    refine ((hle a).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hlt i)).inter ?_
    refine (((hle b).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hlt i))).inter ?_
    refine (MeasurableSet.const _).inter (MeasurableSet.iUnion fun i => ?_)
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (DetourAux.measurable_edge_test hqo i e))
  · intro n ω F hF
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨e₀, he₀⟩ := hne
    have h₀ := hF e₀ he₀
    rw [hS n e₀] at h₀
    obtain ⟨_, _, a, b, ha, hb, hlen, i₀, hi₀a, hi₀b, _⟩ := h₀
    have hab : a < b := hi₀a.trans_lt hi₀b
    have hsub : F.image (fun e : Edge => (e : Sym2 Vertex)) ⊆
        (Finset.Ico a b).image (fun i => s(qo ω i, qo ω (i + 1))) := by
      intro ev hev
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hev
      have hh := hF e he
      rw [hS n e] at hh
      obtain ⟨_, _, a', b', ha', hb', _, i, hia, hib, hie⟩ := hh
      have haa : a' = a := by
        rcases lt_trichotomy a' a with h | h | h
        · exact False.elim ((not_lt_of_ge ha'.1) (ha.2 a' h))
        · exact h
        · exact False.elim ((not_lt_of_ge ha.1) (ha'.2 a h))
      have hbb : b' = b := by
        rcases lt_trichotomy b' b with h | h | h
        · exact False.elim ((not_lt_of_ge hb.1) (hb'.2 b h))
        · exact h
        · exact False.elim ((not_lt_of_ge hb'.1) (hb.2 b' h))
      subst a'
      subst b'
      exact Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨hia, hib⟩, hie⟩
    have hc : F.card ≤ (b - a).toNat := by
      calc F.card = (F.image (fun e : Edge => (e : Sym2 Vertex))).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((Finset.Ico a b).image (fun i => s(qo ω i, qo ω (i + 1)))).card :=
              Finset.card_le_card hsub
        _ ≤ (Finset.Ico a b).card := Finset.card_image_le
        _ = (b - a).toNat := Int.card_Ico a b
    have hc' : (F.card : ℤ) ≤ b - a := by
      have := Int.ofNat_le.2 hc
      rw [Int.toNat_of_nonneg (by omega)] at this
      exact this
    exact (by exact_mod_cast hc' : (F.card : ℝ) ≤ ((b - a : ℤ) : ℝ)).trans hlen

end AhlbergHoffman.A2.PartF
