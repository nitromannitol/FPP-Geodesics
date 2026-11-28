/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Translate
public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.MainCones
public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Back

/-! # The endpoint prefix and merger events imply the pathwise count -/

@[expose] public section

open MeasureTheory Filter Set SimpleGraph
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem expectationEnd_pathwise_count {ω : Config} (hω : IsMetricConfig ω)
    (G H : Fin 6 → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (R S : Fin 6 → Config → ℕ → ℤ × ℤ) (E F : Config → ℕ → ℤ × ℤ)
    (hGcov : ∀ s x z, G s (latticeShift z ω) x = fun n => G s ω (x + z) n - z)
    (hHcov : ∀ s x z, H s (latticeShift z ω) x = fun n => H s ω (x + z) n - z)
    {M : ℕ} (x : Fin M → ℤ × ℤ) (u v : ℤ × ℤ) (m K : ℕ)
    (hMG : ∀ s, latticeShift u ω ∈ expectationMergerEvent (G s) x m)
    (hMH : ∀ s, latticeShift v ω ∈ expectationMergerEvent (H s) x m)
    (hR : ∀ i, (∀ j, R j (latticeShift (u + x i) ω) ∈ rays (latticeShift (u + x i) ω) 0) ∧
      E (latticeShift (u + x i) ω) ∈ rays (latticeShift (u + x i) ω) 0 ∧
      ∀ a b : Fin 6, a < b → EndsCCW (R b (latticeShift (u + x i) ω))
        (E (latticeShift (u + x i) ω)) (R a (latticeShift (u + x i) ω)))
    (hS : ∀ i, (∀ j, S j (latticeShift (v + x i) ω) ∈ rays (latticeShift (v + x i) ω) 0) ∧
      F (latticeShift (v + x i) ω) ∈ rays (latticeShift (v + x i) ω) 0 ∧
      ∀ a b : Fin 6, a < b → EndsCCW (S b (latticeShift (v + x i) ω))
        (F (latticeShift (v + x i) ω)) (S a (latticeShift (v + x i) ω)))
    (hprefixR : ∀ i, latticeShift (u + x i) ω ∈ expectationEnd_prefixEvent G R m K)
    (hprefixS : ∀ i, latticeShift (v + x i) ω ∈ expectationEnd_prefixEvent H S m K)
    (hbackR : ∀ i, ω ∉ expectationEnd_wedgeEvent (R 5) (R 0) (u + x i) (v - u))
    (hbackS : ∀ i, ω ∉ expectationEnd_wedgeEvent (S 5) (S 0) (v + x i) (u - v))
    (hfarR : (K : ℤ) ≤ max |(v - u).1| |(v - u).2|)
    (hfarS : (K : ℤ) ≤ max |(u - v).1| |(u - v).2|)
    (hu : (m : ℤ) < max |u.1| |u.2|) (hv : (m : ℤ) < max |v.1| |v.2|)
    (J : Finset (Fin M))
    (hgeo : ∀ i ∈ J, x i ∈ geoSet ω (u + x i) (v + x i))
    (hno : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → x j ∉ geoSet ω (u + x i) (v + x i))
    (hmain : ∀ i ∈ J, ω ∉ expectationEnd_mainEvent R S (x i) u v) :
    J.card ≤ 36 := by
  have hleft (s : Fin 6) : ∃ z : ℤ × ℤ, ∀ i, ∃ n ≤ m, G s ω (u + x i) n = z :=
    expectationEnd_merger_translate (fun a => hGcov s a u) x (hMG s)
  have hright (s : Fin 6) : ∃ z : ℤ × ℤ, ∀ i, ∃ n ≤ m, H s ω (v + x i) n = z :=
    expectationEnd_merger_translate (fun a => hHcov s a v) x (hMH s)
  choose left hleft using hleft
  choose right hright using hright
  apply expectationEnd_card_le_thirtysix hω J x (fun i => u + x i) (fun i => v + x i)
    left right ?_ hno
  intro i hi
  obtain ⟨α, hα⟩ := expectationEnd_exists_forward_wedge
    (isMetricConfig_latticeShift hω (u + x i)) (hR i).1 (hR i).2.1 (hR i).2.2 (hbackR i)
  obtain ⟨β, hβ⟩ := expectationEnd_exists_forward_wedge
    (isMetricConfig_latticeShift hω (v + x i)) (hS i).1 (hS i).2.1 (hS i).2.2 (hbackS i)
  have hαminor : α ≠ 2 := fun h => hmain i hi
    (expectationEnd_mem_mainEvent R S (Or.inl h) (hgeo i hi) hα hβ)
  have hβminor : β ≠ 2 := fun h => hmain i hi
    (expectationEnd_mem_mainEvent R S (Or.inr h) (hgeo i hi) hα hβ)
  obtain ⟨p, hp, hx⟩ := hgeo i hi
  have heqR : (v + x i) - (u + x i) = v - u := by abel
  have heqS : (u + x i) - (v + x i) = u - v := by abel
  have hL : ∃ s : Fin 6, ∃ a ≤ m, p.getVert a = left s := by
    apply expectationEnd_merger_on_prefix p hp G R left (hprefixR i)
    · simpa only [heqR] using hfarR
    · exact hαminor
    · simpa only [heqR, expectationEnd_wedgeEvent, mem_preimage] using hα
    · intro s
      simpa only [zero_add] using hGcov s 0 (u + x i)
    · exact fun s => hleft s i
  have hT : ∃ t : Fin 6, ∃ b ≤ m, p.reverse.getVert b = right t := by
    apply expectationEnd_merger_on_prefix p.reverse (strip_isGeodesic_reverse hp)
      H S right (hprefixS i)
    · simpa only [heqS] using hfarS
    · exact hβminor
    · simpa only [heqS, expectationEnd_wedgeEvent, mem_preimage] using hβ
    · intro s
      simpa only [zero_add] using hHcov s 0 (v + x i)
    · exact fun s => hright s i
  apply expectationEnd_pair_of_prefix_mergers hp hx left right hL hT
  · have heq : x i - (u + x i) = -u := by abel
    simpa only [← Prod.fst_sub, ← Prod.snd_sub, heq, Prod.fst_neg, Prod.snd_neg, abs_neg] using hu
  · have heq : x i - (v + x i) = -v := by abel
    simpa only [← Prod.fst_sub, ← Prod.snd_sub, heq, Prod.fst_neg, Prod.snd_neg, abs_neg] using hv

end AhlbergHoffman.A2.PartC
