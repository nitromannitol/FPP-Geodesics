/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.CellBlocks
public import AhlbergHoffman.A2.PartD.Route.BoxAverages
public import AhlbergHoffman.A2.PartB.GapSetAux.B09Basic

/-!
# Cell masses and random-offset cell averages

Monotonicity of the cell mass in the cut order, dependence of the cell mass on the block only, the
block origin of `0` for an offset in `K_N`, and the `L¹` convergence of the random-offset box
averages of a bounded observable.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartD

private theorem cellAvg_second {a b b' c : ℕ → ℤ × ℤ} (hc : Coalesce b b') (h : EndsCCW a b c) :
    EndsCCW a b' c :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 h.rotate).rotate.rotate

private theorem cellAvg_third {a b c c' : ℕ → ℤ × ℤ} (hc : Coalesce c c') (h : EndsCCW a b c) :
    EndsCCW a b c' :=
  ((PartA.endsCCW_congr_coalesce_aux hc).1 h.rotate.rotate).rotate

private theorem cellAvg_endsLE_left {E a b c : ℕ → ℤ × ℤ} (hc : Coalesce a b) (h : EndsLE E b c) :
    EndsLE E a c := by
  rcases h with h | h | h
  · exact Or.inl (PartA.coalesce_trans hc h)
  · exact Or.inr (Or.inl (PartA.coalesce_trans hc h))
  · exact Or.inr (Or.inr (cellAvg_second (PartA.coalesce_symmetric hc) h))

private theorem cellAvg_endsLE_right {E a b c : ℕ → ℤ × ℤ} (hc : Coalesce b c) (h : EndsLE E a b) :
    EndsLE E a c := by
  rcases h with h | h | h
  · exact Or.inl (PartA.coalesce_trans h hc)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (cellAvg_third hc h))

private theorem cellAvg_endsLE_trans {E a b c : ℕ → ℤ × ℤ} (h1 : EndsLE E a b) (h2 : EndsLE E b c) :
    EndsLE E a c := by
  rcases h1 with h | h | h
  · exact cellAvg_endsLE_left h h2
  · exact Or.inr (Or.inl h)
  · rcases h2 with h2 | h2 | h2
    · exact cellAvg_endsLE_right h2 (Or.inr (Or.inr h))
    · exact absurd (cellAvg_third h2 h).left_ne_right (fun h => h rfl)
    · exact Or.inr (Or.inr (PartB.B09.endsCCW_trans_cut h h2))

theorem cutMass_eq_of_coalesce (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E : ℕ → ℤ × ℤ) {a b : ℕ → ℤ × ℤ} (h : Coalesce a b) :
    cutMass m ω u E a = cutMass m ω u E b := by
  unfold cutMass
  have hs := PartA.coalesce_symmetric h
  congr 2
  ext x
  simp only [mem_ofPred_eq]
  exact and_congr_right fun _ => ⟨cellAvg_endsLE_right h, cellAvg_endsLE_right hs⟩

theorem cutMassLT_eq_of_coalesce (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E : ℕ → ℤ × ℤ) {a b : ℕ → ℤ × ℤ} (h : Coalesce a b) :
    cutMassLT m ω u E a = cutMassLT m ω u E b := by
  unfold cutMassLT
  have hs := PartA.coalesce_symmetric h
  have key : ∀ {a b : ℕ → ℤ × ℤ}, Coalesce a b → ∀ x, EndsLT E x a → EndsLT E x b := by
    intro a b h x hx
    rcases hx with ⟨h1, h2⟩ | hx
    · exact Or.inl ⟨h1, fun hb => h2 (PartA.coalesce_trans h hb)⟩
    · exact Or.inr (cellAvg_third h hx)
  congr 2
  ext x
  simp only [mem_ofPred_eq]
  exact and_congr_right fun _ => ⟨key h x, key hs x⟩

theorem cellMass_mono (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) (E : ℕ → ℤ × ℤ)
    (N : ℕ) (ω : Config) (U v : ℤ × ℤ) {g g' : ℕ → ℤ × ℤ} (hgg' : EndsLE E g g') :
    cellMass M E N ω U v g ≤ cellMass M E N ω U v g' := by
  unfold cellMass
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  unfold cutMass
  have hsub : {x | x ∈ rays ω (blockOrigin N U v + k) ∧ EndsLE E x g} ⊆
      {x | x ∈ rays ω (blockOrigin N U v + k) ∧ EndsLE E x g'} :=
    fun x hx => ⟨hx.1, cellAvg_endsLE_trans hx.2 hgg'⟩
  exact_mod_cast (M ω (blockOrigin N U v + k)).apply_mono hsub

theorem blockOrigin_zero_of_mem_boxFinset {N : ℕ} {U : ℤ × ℤ} (hU : U ∈ boxFinset N) :
    blockOrigin N U 0 = U := by
  simp only [boxFinset, Finset.mem_product, Finset.mem_Icc] at hU
  have h1 : ((0 : ℤ × ℤ).1 - U.1 + N) / (2 * N + 1) = 0 := Int.ediv_eq_zero_of_lt (by simp; omega)
    (by simp; omega)
  have h2 : ((0 : ℤ × ℤ).2 - U.2 + N) / (2 * N + 1) = 0 := Int.ediv_eq_zero_of_lt (by simp; omega)
    (by simp; omega)
  rw [blockOrigin, h1, h2]; simp

private theorem cellAvg_blockOrigin_eq {N : ℕ} {U x q : ℤ × ℤ}
    (hx : x - (U + (2 * (N : ℤ) + 1) • q) ∈ boxFinset N) :
    blockOrigin N U x = U + (2 * (N : ℤ) + 1) • q := by
  simp only [boxFinset, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx
  have e : ∀ a c : ℤ, -(N : ℤ) ≤ a - (2 * N + 1) * c → a - (2 * N + 1) * c ≤ N →
      (a + N) / (2 * N + 1) = c := by
    intro a c h1 h2
    exact ((Int.ediv_emod_unique (b := 2 * N + 1) (r := a - (2 * N + 1) * c + N)
      (by omega : (0 : ℤ) < 2 * N + 1)).2 ⟨by ring, by omega, by omega⟩).1
  have e1 := e (x.1 - U.1) q.1 (by linarith [hx.1.1]) (by linarith [hx.1.2])
  have e2 := e (x.2 - U.2) q.2 (by linarith [hx.2.1]) (by linarith [hx.2.2])
  rw [blockOrigin, e1, e2]

theorem cellMass_eq_of_cellBlock_eq (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (E : ℕ → ℤ × ℤ) (N : ℕ) (ω : Config) {U u v : ℤ × ℤ}
    (huv : cellBlock N U u = cellBlock N U v) (g : ℕ → ℤ × ℤ) :
    cellMass M E N ω U u g = cellMass M E N ω U v g := by
  have hu : u ∈ cellBlock N U v := huv ▸ mem_cellBlock_self N U u
  obtain ⟨q, hv, huq⟩ := mem_cellBlock_iff.1 hu
  have hor : blockOrigin N U u = blockOrigin N U v := by
    rw [cellAvg_blockOrigin_eq huq, cellAvg_blockOrigin_eq hv]
  unfold cellMass
  rw [hor]

end AhlbergHoffman.A2.PartD
