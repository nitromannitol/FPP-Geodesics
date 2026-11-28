/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux8

/-!
# Helpers for the expected edge–label multiplicity: the marks and the label budget for an edge at the origin
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

open R418.Shield in
theorem measure_binEvent_le_core
    (h01 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℤ → ℤ × ℤ),
      IsBigeodesic (R418.envAct v ω) g ↔ IsBigeodesic ω (fun n => g n + v))
    (h03 : ∀ (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ),
      BusemannLinearTo (R418.envAct v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ)
    (h05 : ∀ (ω ω' : Config) (F : Finset Edge), (∀ e ∉ F, ω' e = ω e) → ∀ x y : ℤ × ℤ,
      |(passageTime ω' x y : ℝ) - passageTime ω x y| ≤ ∑ e ∈ F, |(ω' e : ℝ) - ω e|)
    (h07 : ∀ (ω ω' : Config), (∀ e, ω e ≤ ω' e) → ∀ g : ℕ → ℤ × ℤ, IsRay ω g →
      (∀ (n : ℕ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1)) → ω' e = ω e) → IsRay ω' g)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (D₀ : Set (Plane →L[ℝ] ℝ)) (S : CanonicalData μ D₀)
    (hS : IsCanonicalData P μ D₀ S) (J : Chart μ D₀)
    (h26 : ∀ᵐ ω ∂P, ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g →
      ∃ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ BusemannLinearTo ω (upperArm g) ρ ∧
        BusemannLinearTo ω (lowerArm g) (-ρ))
    (h32 : ∀ᵐ ω ∂P, ∀ (z : ℤ × ℤ) (H : ℝ), 1 ≤ H → (ω ∈ S.tildeR J z H ↔ Confined J ω z H))
    (a₀ b₀ : ℝ≥0) (hab : IsUsableThresholds (edgeLaw P) a₀ b₀) (α β : Plane →L[ℝ] ℝ)
    (hα : α ∈ J.arc) (hβ : β ∈ J.arc) (e : Edge) (w : ℤ × ℤ)
    (he : (e : Sym2 (ℤ × ℤ)) = s(0, w)) (H : ℕ) (hH : 1 ≤ H)
    (h201 : ∀ (P' : Measure (Config × Config)) (X Y : Config × Config → Config) (_ : Measurable X)
      (_ : Measurable Y) (_ : P'.map X ≪ P) (_ : P'.map Y ≪ P),
      ∀ᵐ ω' ∂P', GainStmt J α β (X ω') (Y ω'))
    (h202 : ∀ (l : ℕ), 1 ≤ l → ∀ (b : ℝ), 0 < b → ∀ (P' : Measure (Config × Config))
      [IsProbabilityMeasure P'] (X : Config × Config → Config), Measurable X → P'.map X ≪ P →
      ∀ (mark : ℤ → Set (Config × Config)), (∀ m, NullMeasurableSet (mark m) P') → ∀ (q : ℝ),
      (∀ m, (P' (mark m)).toReal = q) →
      (∀ᵐ ω' ∂P', ∀ m m' : ℤ, m < m' → ω' ∈ mark m → ω' ∈ mark m' →
        (∀ i : ℤ, m < i → i < m' → ω' ∉ mark i) →
          GainBound (X ω') α β (J.site (m' * l)) (J.site (m * l)) b) →
      b / l * q ≤ J.r β - J.r α) :
    (P (binEvent S J b₀ H e α β)).toReal ≤
      (binSpacing J H : ℝ) * (J.r β - J.r α) / (((b₀ : ℝ) - a₀) * (edgeLaw P (Iic a₀)).toReal) := by
  classical
  have hP0 := hP
  obtain ⟨F, hFprob, hiid, -, -⟩ := hP
  set l := binSpacing J H with hl
  have hl3 : 3 ≤ l := by rw [hl]; unfold binSpacing; omega
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hadj0 : grid.Adj 0 w := adj_of_coe_edge he
  have hw1 : ‖w‖ ≤ 1 := norm_le_one_of_adj_zero hadj0
  let kk : ℤ → ℤ × ℤ := fun m => J.site (m * l)
  let em : ℤ → Edge := fun m => Bridge.edgeShift (kk m) e
  have hem : ∀ m, ((em m : Edge) : Sym2 (ℤ × ℤ)) = s(kk m, w + kk m) := fun m =>
    coe_edgeShift_origin he (kk m)
  have hYmeas : ∀ m, Measurable fun p : Config × Config => replace {em m} p.1 p.2 :=
    fun m => measurable_replace {em m}
  have hYlaw : ∀ m, (P.prod P).map (fun p : Config × Config => replace {em m} p.1 p.2) = P :=
    fun m => map_replace hiid {em m}
  have hqmp : ∀ m, Measure.QuasiMeasurePreserving (fun p : Config × Config => replace {em m} p.1 p.2)
      (P.prod P) P := fun m => ⟨hYmeas m, by rw [hYlaw m]⟩
  have hedge : edgeLaw P = F := (hiid.2 (hEdge 0)).map_eq
  have hb : (0 : ℝ) < (b₀ : ℝ) - a₀ := sub_pos.2 (by exact_mod_cast hab.1)
  have hnm : ∀ m, NullMeasurableSet (binEvent S J b₀ H (em m) α β) P := fun m =>
    nullMeasurableSet_binEvent hS J b₀ H (em m) α β
  have hbs : ∀ m, P (binEvent S J b₀ H (em m) α β) = P (binEvent S J b₀ H e α β) := fun m => by
    rw [binEvent_shift hS h01 h03 J b₀ H e α β (kk m)]
    exact measure_envAct_preimage P hP0 (kk m) _
  let mark : ℤ → Set (Config × Config) := fun m =>
    {p | p.1 (em m) ∈ Iic a₀} ∩ (fun p : Config × Config => replace {em m} p.1 p.2) ⁻¹'
      binEvent S J b₀ H (em m) α β
  have hPm : ∀ m, (P.prod P) (mark m) = F (Iic a₀) * P (binEvent S J b₀ H e α β) := fun m => by
    rw [← hbs m]
    exact measure_inter_replace_preimage hiid (em m) measurableSet_Iic (hnm m)
  have hmark : ∀ m, NullMeasurableSet (mark m) (P.prod P) := fun m =>
    (((measurable_pi_apply (em m)).comp measurable_fst) measurableSet_Iic).nullMeasurableSet.inter
      ((hnm m).preimage (hqmp m))
  have hXl : (P.prod P).map Prod.fst ≪ P := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hcons : ∀ᵐ p ∂(P.prod P), ∀ m m' : ℤ, m < m' → p ∈ mark m → p ∈ mark m' →
      (∀ i : ℤ, m < i → i < m' → p ∉ mark i) →
        GainBound (p.1) α β (J.site (m' * l)) (J.site (m * l)) ((b₀ : ℝ) - a₀) := by
    have a1 : ∀ᵐ p ∂(P.prod P), ∀ m, GainStmt J α β p.1 (replace {em m} p.1 p.2) :=
      ae_all_iff.2 fun m => h201 (P.prod P) Prod.fst (fun p => replace {em m} p.1 p.2)
        measurable_fst (hYmeas m) hXl (by rw [hYlaw m])
    have a2 : ∀ᵐ p ∂(P.prod P), ∀ m, ∀ g : ℤ → ℤ × ℤ, Function.Injective g →
        IsBigeodesic (replace {em m} p.1 p.2) g → ∃ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧
          BusemannLinearTo (replace {em m} p.1 p.2) (upperArm g) ρ ∧
          BusemannLinearTo (replace {em m} p.1 p.2) (lowerArm g) (-ρ) :=
      ae_all_iff.2 fun m => ae_of_ae_map (hYmeas m).aemeasurable (by rw [hYlaw m]; exact h26)
    have a3 : ∀ᵐ p ∂(P.prod P), ∀ m, ∀ (z : ℤ × ℤ) (H' : ℝ), 1 ≤ H' →
        (replace {em m} p.1 p.2 ∈ S.tildeR J z H' ↔ Confined J (replace {em m} p.1 p.2) z H') :=
      ae_all_iff.2 fun m => ae_of_ae_map (hYmeas m).aemeasurable (by rw [hYlaw m]; exact h32)
    have a4 : ∀ᵐ p ∂(P.prod P), p.1 ∈ S.Ω₀ :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact hS.ae_mem_Ω₀)
    filter_upwards [a1, a2, a3, a4] with p g1 g2 g3 g4
    intro m m' hmm' hm hm' _
    obtain ⟨hs1, ⟨⟨_, htil1, hb1⟩, hex1⟩⟩ := hm
    obtain ⟨hs2, ⟨⟨_, htil2, hb2⟩, _⟩⟩ := hm'
    have hYeq : ∀ m'' : ℤ, ∀ e', e' ≠ em m'' → replace {em m''} p.1 p.2 e' = p.1 e' := by
      intro m'' e' hne
      simp [replace, hne]
    have hu := (hS.rayEvent.2.2.2 p.1 (S.Ω₀_subset_Ωray g4)).1
    have hmem : ∀ m'' : ℤ, kk m'' ∈ ((em m'' : Edge) : Sym2 (ℤ × ℤ)) ∧
        (w + kk m'') ∈ ((em m'' : Edge) : Sym2 (ℤ × ℤ)) := fun m'' => by
      rw [hem m'']; exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
    have hHreal : (1 : ℝ) ≤ H := hHr
    have hnorm : ∀ m'', ‖(w + kk m'') - kk m''‖ ≤ 1 := fun m'' => by simpa using hw1
    have hx : ∀ m'' : ℤ, J.x1 (kk m'') = m'' * l := fun m'' => J.x1_site _
    refine pair_gain h05 (fun ω ω' hle g hg hE => (h07 ω ω' hle g hg hE)) J α β hα hβ hHreal hab.1
      (e1 := em m) (e1' := em m') (hem m) (hem m') (adj_of_coe_edge (hem m)) (adj_of_coe_edge (hem m'))
      (hnorm m) (X := p.1) (Y := replace {em m} p.1 p.2) (Y' := replace {em m'} p.1 p.2)
      (by simpa using hs1) (by simpa [replace] using hb1) (hYeq m) (by simpa using hs2)
      (by simpa [replace] using hb2) (hYeq m') (g1 m) hex1
      ((g3 m _ _ hHreal).1 (htil1 _ (hmem m).1))
      (fun g hi hb => by obtain ⟨ρ, -, h1, h2⟩ := g2 m g hi hb; exact ⟨ρ, h1, h2⟩)
      ((g3 m' _ _ hHreal).1 (htil2 _ (hmem m').1)) ((g3 m' _ _ hHreal).1 (htil2 _ (hmem m').2))
      hu (by simp [kk, Chart.x2_site]) ?_ ?_
    · rw [hx, hx]
      exact mul_lt_mul_of_pos_right hmm' (by exact_mod_cast (by omega : 0 < l))
    · rw [hx, hx]
      have hs := J.s_pos
      have hge := binSpacing_ge J H
      have hlr : (l : ℝ) = binSpacing J H := rfl
      have hΔ : (l : ℝ) ≤ ((m' * l : ℤ) : ℝ) - ((m * l : ℤ) : ℝ) := by
        have : (1 : ℤ) ≤ m' - m := by omega
        have h2 : (l : ℤ) ≤ (m' - m) * l := by nlinarith
        have h3 : ((l : ℤ) : ℝ) ≤ (((m' - m) * l : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at h3 ⊢
        linarith
      have e1 : (1 + (H + 1 + J.s)) / J.s = (H + 2) / J.s + 1 := by field_simp; ring
      have e2 : (H + (H + 1 + J.s)) / J.s = (2 * H + 1) / J.s + 1 := by field_simp; ring
      have d1 : (H + 2 : ℝ) / J.s ≤ (2 * H + 3) / J.s := div_le_div_of_nonneg_right (by linarith) hs.le
      have d2 : (2 * H + 1 : ℝ) / J.s ≤ (2 * H + 3) / J.s := div_le_div_of_nonneg_right (by linarith) hs.le
      rw [e1, e2]
      refine max_lt ?_ ?_ <;> linarith
  have key := h202 l (by omega) _ hb (P.prod P) Prod.fst measurable_fst hXl mark hmark
    (F (Iic a₀) * P (binEvent S J b₀ H e α β)).toReal (fun m => by rw [hPm m]) hcons
  have hpa : 0 < (F (Iic a₀)).toReal := by
    have := hab.2.1
    rw [hedge] at this
    exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
  rw [hedge, ENNReal.toReal_mul] at *
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left key hl0.le
  have e1 : (l : ℝ) * ((b₀ - a₀ : ℝ) / l * ((F (Iic a₀)).toReal * (P (binEvent S J b₀ H e α β)).toReal)) =
      ((b₀ : ℝ) - a₀) * ((F (Iic a₀)).toReal * (P (binEvent S J b₀ H e α β)).toReal) := by
    field_simp
  rw [e1] at h2
  nlinarith

end AhlbergHoffman.Bigeo.Part2
