/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.BasicBorel
public import AhlbergHoffman.A2.PartF.Route.Telescoping.BasicShift
public import AhlbergHoffman.A2.PartF.Route.Telescoping.Chain
public import AhlbergHoffman.A2.PartF.Stmt.Telescoping

/-!
# The pathwise telescoping of the truncated crossing excess

For the returns `k₁ < … < k_r` of `ω` to `B_I` in `[0, N - 1]` the first return of `k_i ℓ e₁` is `k_{i+1} ℓ e₁`,
so the crossing excess at `k_i ℓ e₁` is `crossingSum` at `(k_i ℓ e₁, k_{i+1} ℓ e₁)`; these sums over `i < r` telescope by
additivity of the Busemann cocycles of `C.G α` and `C.G (-β)`, and the last term is bounded by the truncation `M`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

/-- Telescoping along the consecutive elements of a finite set of indices: if every element `k ≠ m` of the finite
set `S ⊆ [a, m]` (`a` the least and `m` the greatest element) carries `v k = F k k'` with `k'` the next element of
`S`, and `F` is additive, then the sum of `v` over `S` minus its last element is `F a m`. -/
theorem sum_erase_eq_of_next (F : ℕ → ℕ → ℝ) (hF : ∀ a b c, F a c = F a b + F b c) (v : ℕ → ℝ) :
    ∀ (n : ℕ) (S : Finset ℕ), S.card = n → ∀ m ∈ S, (∀ k ∈ S, k ≤ m) → ∀ a ∈ S, (∀ k ∈ S, a ≤ k) →
      (∀ k ∈ S, k ≠ m → ∃ k' ∈ S, k < k' ∧ (∀ j ∈ S, k < j → k' ≤ j) ∧ v k = F k k') →
      ∑ k ∈ S.erase m, v k = F a m := by
  have hFaa : ∀ a, F a a = 0 := fun a => by
    have := hF a a a
    linarith
  intro n
  induction n with
  | zero =>
    intro S hS m hm
    exact absurd (Finset.card_eq_zero.1 hS ▸ hm) (by simp)
  | succ n ih =>
    intro S hS m hm hmax a ha hmin hnext
    by_cases ham : a = m
    · subst ham
      have : S.erase a = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun k hk => ?_
        have h1 := hmax k (Finset.mem_of_mem_erase hk)
        have h2 := hmin k (Finset.mem_of_mem_erase hk)
        exact (Finset.mem_erase.1 hk).1 (le_antisymm h1 h2)
      rw [this, Finset.sum_empty, hFaa]
    · obtain ⟨a', ha'S, haa', ha'min, hva⟩ := hnext a ha ham
      have hS' : (S.erase a).card = n := by
        rw [Finset.card_erase_of_mem ha, hS]
        rfl
      have hma : m ≠ a := fun h => ham h.symm
      have hih := ih (S.erase a) hS' m (Finset.mem_erase.2 ⟨hma, hm⟩)
        (fun k hk => hmax k (Finset.mem_of_mem_erase hk)) a'
        (Finset.mem_erase.2 ⟨ne_of_gt haa', ha'S⟩)
        (fun k hk => ha'min k (Finset.mem_of_mem_erase hk)
          (lt_of_le_of_ne (hmin k (Finset.mem_of_mem_erase hk)) (Ne.symm (Finset.mem_erase.1 hk).1)))
        (by
          intro k hk hkm
          obtain ⟨hka, hkS⟩ := Finset.mem_erase.1 hk
          obtain ⟨k', hk'S, hkk', hk'min, hvk⟩ := hnext k hkS hkm
          have hak : a < k := lt_of_le_of_ne (hmin k hkS) (Ne.symm hka)
          exact ⟨k', Finset.mem_erase.2 ⟨ne_of_gt (hak.trans hkk'), hk'S⟩, hkk',
            fun j hj hkj => hk'min j (Finset.mem_of_mem_erase hj) hkj, hvk⟩)
      have herase : S.erase m = insert a ((S.erase a).erase m) := by
        rw [Finset.erase_right_comm]
        exact (Finset.insert_erase (Finset.mem_erase.2 ⟨ham, ha⟩)).symm
      rw [herase, Finset.sum_insert (by simp), hih, hva, ← hF]

/-- Additivity of `crossingSum` along three vertices (additivity of the two Busemann cocycles). -/
theorem crossingSum_add {C : Canon} {α β : Slope} {ω : Config} {gα gβ : ℕ → Vertex}
    (hα : IsBusemann ω gα (C.B α ω)) (hβ : IsBusemann ω gβ (C.B (-β) ω)) (a b c : Vertex) :
    crossingSum C α β ω a c = crossingSum C α β ω a b + crossingSum C α β ω b c := by
  unfold crossingSum
  rw [R418.isBusemann_add hα c b a, R418.isBusemann_add hβ c b a]
  ring

theorem latPt_fst (H₀ : ℝ) (k : ℕ) : (latPt H₀ k).1 = (ell H₀ : ℤ) * k := rfl

theorem ell_pos_int (H₀ : ℝ) : (0 : ℤ) < (ell H₀ : ℤ) := by
  have := two_le_ell H₀
  omega

theorem latPt_fst_lt_iff (H₀ : ℝ) (j k : ℕ) : (latPt H₀ j).1 < (latPt H₀ k).1 ↔ j < k := by
  rw [latPt_fst, latPt_fst]
  have := ell_pos_int H₀
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : (k : ℤ) ≤ j := by exact_mod_cast hc
    nlinarith
  · intro h
    have : (j : ℤ) < k := by exact_mod_cast h
    nlinarith

theorem latPt_fst_le_iff (H₀ : ℝ) (j k : ℕ) : (latPt H₀ j).1 ≤ (latPt H₀ k).1 ↔ j ≤ k := by
  rw [← not_lt, ← not_lt, latPt_fst_lt_iff]

end TelescopingAux

open TelescopingAux

/-- **Pathwise telescoping.** -/
theorem Route.F317 (hF316 : Stmt.F316) : Stmt.F317 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ α β hαβ H₀ hH₀ B hB X₀ hX₀
  have hα : α ∈ slopeSet P := hQ.1 hαβ.1
  have hβ : -β ∈ slopeSet P := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hαβ.2.2.1)
  have hshift : ∀ᵐ ω ∂P, ∀ k : ℕ, IsCrossingExcess H₀ C α β B 0 (latticeShift (latPt H₀ k) ω)
      (X₀ (latticeShift (latPt H₀ k) ω)) :=
    ae_all_iff.2 fun k =>
      (measurePreserving_latticeShift hP _).quasiMeasurePreserving.tendsto_ae.eventually hX₀
  filter_upwards [hshift, hF316 P hP hμ hQ hC hJ hαβ hH₀ hB, (hC α hα).2, (hC (-β) hβ).2] with ω hsh h316
    hbα hbβ
  intro M N hM
  have hX : ∀ k : ℕ, IsCrossingExcess H₀ C α β B (latPt H₀ k) ω (X₀ (latticeShift (latPt H₀ k) ω)) :=
    fun k => (h316 _ (latPt_mem H₀ k) _).1 (hsh k)
  have hzero : ∀ k : ℕ, ω ∉ B (latPt H₀ k) → min (X₀ (latticeShift (latPt H₀ k) ω)) M = 0 := fun k hk => by
    rw [(hX k).2 hk]
    exact min_eq_left hM.le
  refine ⟨fun hno => ?_, fun k₁ k₂ hk₁ hk₂ hB₁ hB₂ hext => ?_⟩
  · refine Finset.sum_eq_zero fun k hk => hzero k (hno k (Finset.mem_range.1 hk))
  · set S : Finset ℕ := (Finset.range N).filter fun k => ω ∈ B (latPt H₀ k) with hS
    have hmemS : ∀ k, k ∈ S ↔ k < N ∧ ω ∈ B (latPt H₀ k) := fun k => by
      rw [hS, Finset.mem_filter, Finset.mem_range]
    have hk₁S : k₁ ∈ S := (hmemS k₁).2 ⟨hk₁, hB₁⟩
    have hk₂S : k₂ ∈ S := (hmemS k₂).2 ⟨hk₂, hB₂⟩
    have hsum : ∑ k ∈ Finset.range N, min (X₀ (latticeShift (latPt H₀ k) ω)) M =
        ∑ k ∈ S, min (X₀ (latticeShift (latPt H₀ k) ω)) M := by
      refine (Finset.sum_filter_of_ne fun k hk hne => ?_).symm
      by_contra hcon
      exact hne (hzero k hcon)
    have hnext : ∀ k ∈ S, k ≠ k₂ → ∃ k' ∈ S, k < k' ∧ (∀ j ∈ S, k < j → k' ≤ j) ∧
        X₀ (latticeShift (latPt H₀ k) ω) = crossingSum C α β ω (latPt H₀ k) (latPt H₀ k') := by
      intro k hkS hne
      obtain ⟨hkN, hkB⟩ := (hmemS k).1 hkS
      obtain ⟨y, hy, hvy⟩ := (hX k).1 hkB
      obtain ⟨j, rfl⟩ := hy.1
      have hjk : k < j := by
        have h := hy.2.1
        have hl := ell_pos_int H₀
        change (ell H₀ : ℤ) * k < (ell H₀ : ℤ) * j at h
        by_contra hc
        push Not at hc
        nlinarith
      have hjy : ((ell H₀ : ℤ) * j, 0) = latPt H₀ j.toNat := by
        unfold latPt
        rw [Int.toNat_of_nonneg (by omega)]
      rw [hjy] at hy hvy
      have hkk₂ : k < k₂ := lt_of_le_of_ne (hext k hkN hkB).2 hne
      have hmin : ∀ i : ℕ, ω ∈ B (latPt H₀ i) → k < i → j.toNat ≤ i := fun i hi hki =>
        (latPt_fst_le_iff H₀ _ _).1
          (hy.2.2.2 (latPt H₀ i) (latPt_mem H₀ i) ((latPt_fst_lt_iff H₀ _ _).2 hki) hi)
      have hj₂ : j.toNat ≤ k₂ := hmin k₂ hB₂ hkk₂
      refine ⟨j.toNat, (hmemS _).2 ⟨lt_of_le_of_lt hj₂ hk₂, hy.2.2.1⟩, by omega, fun i hi hki =>
        hmin i ((hmemS i).1 hi).2 hki, hvy⟩
    have htele := sum_erase_eq_of_next (fun a b => crossingSum C α β ω (latPt H₀ a) (latPt H₀ b))
      (fun a b c => crossingSum_add (hbα 0) (hbβ 0) _ _ _) (fun k => X₀ (latticeShift (latPt H₀ k) ω))
      S.card S rfl k₂ hk₂S (fun k hk => ((hext k ((hmemS k).1 hk).1 ((hmemS k).1 hk).2).2)) k₁ hk₁S
      (fun k hk => ((hext k ((hmemS k).1 hk).1 ((hmemS k).1 hk).2).1)) hnext
    change ∑ k ∈ Finset.range N, min (X₀ (latticeShift (latPt H₀ k) ω)) M ≤
      M + crossingSum C α β ω (latPt H₀ k₁) (latPt H₀ k₂)
    rw [hsum, ← Finset.add_sum_erase S _ hk₂S]
    have h1 : ∑ k ∈ S.erase k₂, min (X₀ (latticeShift (latPt H₀ k) ω)) M ≤
        ∑ k ∈ S.erase k₂, X₀ (latticeShift (latPt H₀ k) ω) :=
      Finset.sum_le_sum fun k _ => min_le_left _ _
    have h2 := min_le_right (X₀ (latticeShift (latPt H₀ k₂) ω)) M
    linarith

end AhlbergHoffman.A2.PartF
