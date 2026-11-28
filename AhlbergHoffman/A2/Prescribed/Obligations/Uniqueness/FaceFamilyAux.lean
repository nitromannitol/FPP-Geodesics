/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.ContactAuxGeometry
public import AhlbergHoffman.A2.Prescribed.Core.DualBall

/-!
# Auxiliary lemmas for the smooth cover of a contact arc

Throughout `r` is a supporting form, `S_r = contactArc μ r`, and a point `u ∈ S_r` is normalised to the
boundary point `(μ u)⁻¹ • u` of the unit ball, where `r` takes the value `1`.

* a point of `S_r` is smooth iff `r` is the only supporting form at its normalisation;
* open convex combinations of two distinct normalised contact points have `r` as their only supporting
  form;
* among three distinct points of `S_r` one is smooth (the middle one on the line `{r = 1}`), so the
  nonsmooth points of `S_r` form a finite set.
-/

public section

open Set Filter Topology

namespace AhlbergHoffman.A2.Prescribed

theorem faceFamily_pos_of_norm_eq_one {μ : PlaneNorm} {u : Plane} (hu : ‖u‖ = 1) :
    0 < μ.1 u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  exact AhlbergHoffman.Convex.pos_of_ne_zero μ.2 hu0

theorem faceFamily_mu_normalize {μ : PlaneNorm} {u : Plane} (hu : ‖u‖ = 1) :
    μ.1 ((μ.1 u)⁻¹ • u) = 1 := by
  have hpos := faceFamily_pos_of_norm_eq_one (μ := μ) hu
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

theorem faceFamily_r_normalize {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {u : Plane}
    (hu : u ∈ AhlbergHoffman.contactArc μ r) : r ((μ.1 u)⁻¹ • u) = 1 := by
  have hpos := faceFamily_pos_of_norm_eq_one (μ := μ) hu.1
  rw [map_smul, smul_eq_mul, ← hu.2, inv_mul_cancel₀ hpos.ne']

/-- For a point of `S_r`: smooth iff `r` is the unique supporting form at the normalisation. -/
theorem faceFamily_isSmooth_iff {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    {u : Plane} (hu : u ∈ AhlbergHoffman.contactArc μ r) :
    IsSmoothDirection μ u ↔ supportSet μ ((μ.1 u)⁻¹ • u) = {r} := by
  have hmem : r ∈ supportSet μ ((μ.1 u)⁻¹ • u) := ⟨hr, faceFamily_r_normalize hu⟩
  constructor
  · rintro ⟨-, -, ρ, hρ⟩
    rw [hρ] at hmem ⊢
    rw [mem_singleton_iff.1 hmem]
  · intro h
    exact ⟨hu.1, faceFamily_mu_normalize hu.1, r, h⟩

/-- A boundary point with `r p = 1` gives the contact direction `p / ‖p‖`. -/
theorem faceFamily_normalize_mem {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} {p : Plane}
    (hp : μ.1 p = 1) (hrp : r p = 1) :
    ‖p‖⁻¹ • p ∈ AhlbergHoffman.contactArc μ r ∧
      (μ.1 (‖p‖⁻¹ • p))⁻¹ • (‖p‖⁻¹ • p) = p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hmu : μ.1 (‖p‖⁻¹ • p) = ‖p‖⁻¹ := by
    rw [map_smul_eq_mul, hp, mul_one, norm_inv, norm_norm]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [hmu, map_smul, hrp, smul_eq_mul, mul_one]
  · rw [hmu, inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- Normalisation is injective on unit vectors. -/
theorem faceFamily_normalize_inj {μ : PlaneNorm} {u u' : Plane} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (h : (μ.1 u)⁻¹ • u = (μ.1 u')⁻¹ • u') : u = u' := by
  have hpos := faceFamily_pos_of_norm_eq_one (μ := μ) hu
  have hpos' := faceFamily_pos_of_norm_eq_one (μ := μ) hu'
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, hu, hu', norm_inv, norm_inv, Real.norm_of_nonneg hpos.le,
    Real.norm_of_nonneg hpos'.le, mul_one, mul_one] at hn
  have hμ : μ.1 u = μ.1 u' := inv_inj.1 hn
  rw [← hμ] at h
  exact smul_right_injective _ (inv_ne_zero hpos.ne') h

/-- Open convex combinations of two distinct points of the contact face have `r` as only support. -/
theorem faceFamily_supportSet_combo {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    {q₁ q₂ : Plane} (hμ₁ : μ.1 q₁ = 1) (hr₁ : r q₁ = 1) (hμ₂ : μ.1 q₂ = 1) (hr₂ : r q₂ = 1)
    (hne : q₁ ≠ q₂) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1) :
    μ.1 (α • q₁ + β • q₂) = 1 ∧ r (α • q₁ + β • q₂) = 1 ∧
      supportSet μ (α • q₁ + β • q₂) = {r} := by
  have hrp : r (α • q₁ + β • q₂) = 1 := by
    rw [map_add, map_smul, map_smul, hr₁, hr₂, smul_eq_mul, smul_eq_mul]
    linarith
  have hμp : μ.1 (α • q₁ + β • q₂) = 1 := by
    apply le_antisymm
    · calc μ.1 (α • q₁ + β • q₂) ≤ μ.1 (α • q₁) + μ.1 (β • q₂) := map_add_le_add _ _ _
        _ = α * μ.1 q₁ + β * μ.1 q₂ := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg hα.le,
            Real.norm_of_nonneg hβ.le]
        _ = 1 := by rw [hμ₁, hμ₂]; linarith
    · rw [← hrp]
      exact AhlbergHoffman.Convex.IsSupporting.le μ.2 hr _
  refine ⟨hμp, hrp, Set.ext fun s => ?_⟩
  constructor
  · intro hs
    have hs1 : s q₁ ≤ 1 := by
      have := AhlbergHoffman.Convex.IsSupporting.le μ.2 hs.1 q₁
      rwa [hμ₁] at this
    have hs2 : s q₂ ≤ 1 := by
      have := AhlbergHoffman.Convex.IsSupporting.le μ.2 hs.1 q₂
      rwa [hμ₂] at this
    have hsp : α * s q₁ + β * s q₂ = 1 := by
      have := hs.2
      rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    have e1 : s q₁ = 1 := by
      by_contra hne1
      have hlt : s q₁ < 1 := lt_of_le_of_ne hs1 hne1
      nlinarith [mul_pos hα (sub_pos.2 hlt), mul_nonneg hβ.le (sub_nonneg.2 hs2)]
    have e2 : s q₂ = 1 := by
      by_contra hne2
      have hlt : s q₂ < 1 := lt_of_le_of_ne hs2 hne2
      nlinarith [mul_pos hβ (sub_pos.2 hlt), mul_nonneg hα.le (sub_nonneg.2 hs1)]
    obtain ⟨hu₁, hback₁⟩ := faceFamily_normalize_mem hμ₁ hr₁
    obtain ⟨hu₂, hback₂⟩ := faceFamily_normalize_mem hμ₂ hr₂
    have hu12 : ‖q₁‖⁻¹ • q₁ ≠ ‖q₂‖⁻¹ • q₂ := by
      intro h
      apply hne
      rw [← hback₁, ← hback₂, h]
    have hsu₁ : s (‖q₁‖⁻¹ • q₁) = r (‖q₁‖⁻¹ • q₁) := by
      rw [map_smul, map_smul, e1, hr₁]
    have hsu₂ : s (‖q₂‖⁻¹ • q₂) = r (‖q₂‖⁻¹ • q₂) := by
      rw [map_smul, map_smul, e2, hr₂]
    exact AhlbergHoffman.A2.PartA.linearMap_eq_of_contact_pair hu₁ hu₂ hu12 hsu₁ hsu₂
  · intro hs
    rcases Set.mem_singleton_iff.mp hs with rfl
    exact ⟨hr, hrp⟩

/-- The coordinate along the line `{r = 1}`. -/
@[expose] noncomputable def faceFamilyCoord (r : Plane →L[ℝ] ℝ) (q : Plane) : ℝ :=
  r AhlbergHoffman.Convex.e0 * q 1 - r AhlbergHoffman.Convex.e1 * q 0

theorem faceFamilyCoord_combo (r : Plane →L[ℝ] ℝ) (α β : ℝ) (x y : Plane) :
    faceFamilyCoord r (α • x + β • y) = α * faceFamilyCoord r x + β * faceFamilyCoord r y := by
  simp only [faceFamilyCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem faceFamily_eq_of_coord_eq {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0) {x y : Plane}
    (h1 : r x = r y) (h2 : faceFamilyCoord r x = faceFamilyCoord r y) : x = y := by
  have hexp (q : Plane) :
      r q = q 0 * r AhlbergHoffman.Convex.e0 + q 1 * r AhlbergHoffman.Convex.e1 := by
    conv_lhs => rw [AhlbergHoffman.Convex.decomp q]
    simp only [map_add, map_smul, smul_eq_mul]
  have hab : r AhlbergHoffman.Convex.e0 ^ 2 + r AhlbergHoffman.Convex.e1 ^ 2 ≠ 0 := by
    intro h
    have ha0 : r AhlbergHoffman.Convex.e0 = 0 := by
      nlinarith [sq_nonneg (r AhlbergHoffman.Convex.e0), sq_nonneg (r AhlbergHoffman.Convex.e1)]
    have hb0 : r AhlbergHoffman.Convex.e1 = 0 := by
      nlinarith [sq_nonneg (r AhlbergHoffman.Convex.e0), sq_nonneg (r AhlbergHoffman.Convex.e1)]
    apply hr
    ext q
    rw [hexp q, ha0, hb0]
    simp
  unfold faceFamilyCoord at h2
  generalize r AhlbergHoffman.Convex.e0 = a at *
  generalize r AhlbergHoffman.Convex.e1 = b at *
  rw [hexp x, hexp y] at h1
  have E1 : a * (x 0 - y 0) + b * (x 1 - y 1) = 0 := by linarith
  have E2 : a * (x 1 - y 1) - b * (x 0 - y 0) = 0 := by linarith
  have h0 : (a ^ 2 + b ^ 2) * (x 0 - y 0) = 0 := by linear_combination a * E1 - b * E2
  have h1' : (a ^ 2 + b ^ 2) * (x 1 - y 1) = 0 := by linear_combination b * E1 + a * E2
  have d0 := (mul_eq_zero.mp h0).resolve_left hab
  have d1 := (mul_eq_zero.mp h1').resolve_left hab
  rw [AhlbergHoffman.Convex.eq_iff]
  constructor <;> linarith

/-- Three points of the line `{r = 1}` with increasing coordinates: the middle one is an open convex
combination of the outer two. -/
theorem faceFamily_exists_between {r : Plane →L[ℝ] ℝ} (hr : r ≠ 0) {q₁ q₂ q₃ : Plane}
    (hr₁ : r q₁ = 1) (hr₂ : r q₂ = 1) (hr₃ : r q₃ = 1)
    (h12 : faceFamilyCoord r q₁ < faceFamilyCoord r q₂)
    (h23 : faceFamilyCoord r q₂ < faceFamilyCoord r q₃) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ q₂ = α • q₁ + β • q₃ := by
  have hd : 0 < faceFamilyCoord r q₃ - faceFamilyCoord r q₁ := by linarith
  refine ⟨(faceFamilyCoord r q₃ - faceFamilyCoord r q₂) / (faceFamilyCoord r q₃ - faceFamilyCoord r q₁),
    (faceFamilyCoord r q₂ - faceFamilyCoord r q₁) / (faceFamilyCoord r q₃ - faceFamilyCoord r q₁),
    div_pos (by linarith) hd, div_pos (by linarith) hd, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq hd.ne']
    ring
  · apply faceFamily_eq_of_coord_eq hr
    · rw [map_add, map_smul, map_smul, hr₁, hr₂, hr₃, smul_eq_mul, smul_eq_mul]
      rw [mul_one, mul_one, ← add_div, eq_comm, div_eq_one_iff_eq hd.ne']
      ring
    · rw [faceFamilyCoord_combo]
      field_simp
      ring

/-- The middle point (in the coordinate along `{r = 1}`) of three points of `S_r` is smooth. -/
theorem faceFamily_isSmooth_of_between {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    {u₁ u₂ u₃ : Plane} (h₁ : u₁ ∈ AhlbergHoffman.contactArc μ r)
    (h₂ : u₂ ∈ AhlbergHoffman.contactArc μ r) (h₃ : u₃ ∈ AhlbergHoffman.contactArc μ r)
    (h12 : faceFamilyCoord r ((μ.1 u₁)⁻¹ • u₁) < faceFamilyCoord r ((μ.1 u₂)⁻¹ • u₂))
    (h23 : faceFamilyCoord r ((μ.1 u₂)⁻¹ • u₂) < faceFamilyCoord r ((μ.1 u₃)⁻¹ • u₃)) :
    IsSmoothDirection μ u₂ := by
  have hr0 : r ≠ 0 := AhlbergHoffman.Convex.IsSupporting.ne_zero hr
  obtain ⟨α, β, hα, hβ, hαβ, hmid⟩ := faceFamily_exists_between hr0
    (faceFamily_r_normalize h₁) (faceFamily_r_normalize h₂) (faceFamily_r_normalize h₃) h12 h23
  have hne : (μ.1 u₁)⁻¹ • u₁ ≠ (μ.1 u₃)⁻¹ • u₃ := by
    intro h
    rw [h] at h12
    linarith
  have := faceFamily_supportSet_combo hr (faceFamily_mu_normalize h₁.1) (faceFamily_r_normalize h₁)
    (faceFamily_mu_normalize h₃.1) (faceFamily_r_normalize h₃) hne hα hβ hαβ
  rw [← hmid] at this
  exact (faceFamily_isSmooth_iff hr h₂).2 this.2.2

/-- Among three distinct points of `S_r` one is smooth. -/
theorem faceFamily_exists_smooth_of_three {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ}
    (hr : IsSupporting μ r) {u₁ u₂ u₃ : Plane} (h₁ : u₁ ∈ AhlbergHoffman.contactArc μ r)
    (h₂ : u₂ ∈ AhlbergHoffman.contactArc μ r) (h₃ : u₃ ∈ AhlbergHoffman.contactArc μ r)
    (h12 : u₁ ≠ u₂) (h23 : u₂ ≠ u₃) (h13 : u₁ ≠ u₃) :
    IsSmoothDirection μ u₁ ∨ IsSmoothDirection μ u₂ ∨ IsSmoothDirection μ u₃ := by
  have hr0 : r ≠ 0 := AhlbergHoffman.Convex.IsSupporting.ne_zero hr
  have key : ∀ {a b : Plane}, a ∈ AhlbergHoffman.contactArc μ r →
      b ∈ AhlbergHoffman.contactArc μ r → a ≠ b →
      faceFamilyCoord r ((μ.1 a)⁻¹ • a) ≠ faceFamilyCoord r ((μ.1 b)⁻¹ • b) := by
    intro a b ha hb hab hc
    apply hab
    exact faceFamily_normalize_inj ha.1 hb.1
      (faceFamily_eq_of_coord_eq hr0 ((faceFamily_r_normalize ha).trans
        (faceFamily_r_normalize hb).symm) hc)
  have c12 := key h₁ h₂ h12
  have c23 := key h₂ h₃ h23
  have c13 := key h₁ h₃ h13
  rcases lt_or_gt_of_ne c12 with a | a <;> rcases lt_or_gt_of_ne c23 with b | b <;>
    rcases lt_or_gt_of_ne c13 with c | c
  all_goals first
    | (exfalso; linarith)
    | exact Or.inr (Or.inl (faceFamily_isSmooth_of_between hr h₁ h₂ h₃ a b))
    | exact Or.inr (Or.inr (faceFamily_isSmooth_of_between hr h₁ h₃ h₂ c b))
    | exact Or.inl (faceFamily_isSmooth_of_between hr h₃ h₁ h₂ c a)
    | exact Or.inl (faceFamily_isSmooth_of_between hr h₂ h₁ h₃ a c)
    | exact Or.inr (Or.inr (faceFamily_isSmooth_of_between hr h₂ h₃ h₁ b c))
    | exact Or.inr (Or.inl (faceFamily_isSmooth_of_between hr h₃ h₂ h₁ b a))

theorem faceFamily_finite_of_no_three {α : Type*} {N : Set α}
    (h : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a ≠ b → b ≠ c → a ≠ c → False) : N.Finite := by
  by_cases hsub : N.Subsingleton
  · exact hsub.finite
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 hsub
    refine (Set.toFinite {a, b}).subset fun c hc => ?_
    by_contra hcab
    have hca : c ≠ a := fun h' => hcab (Or.inl h')
    have hcb : c ≠ b := fun h' => hcab (Or.inr h')
    exact h a ha b hb c hc hab hcb.symm hca.symm

/-- The nonsmooth directions of a contact arc form a finite set. -/
theorem faceFamily_nonsmooth_finite {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r) :
    {u : Plane | u ∈ AhlbergHoffman.contactArc μ r ∧ ¬ IsSmoothDirection μ u}.Finite := by
  refine faceFamily_finite_of_no_three fun a ha b hb c hc hab hbc hac => ?_
  rcases faceFamily_exists_smooth_of_three hr ha.1 hb.1 hc.1 hab hbc hac with h | h | h
  · exact ha.2 h
  · exact hb.2 h
  · exact hc.2 h

/-- In a nontrivial contact arc every point is a limit of smooth points of the arc with supporting
form `r`. -/
theorem faceFamily_exists_smooth_seq {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r)
    (hnt : (AhlbergHoffman.contactArc μ r).Nontrivial) {u : Plane}
    (hu : u ∈ AhlbergHoffman.contactArc μ r) :
    ∃ w : ℕ → Plane, (∀ n, w n ∈ AhlbergHoffman.contactArc μ r ∧ IsSmoothDirection μ (w n) ∧
        supportSet μ ((μ.1 (w n))⁻¹ • w n) = {r}) ∧ Tendsto w atTop (𝓝 u) := by
  obtain ⟨u', hu', hne⟩ := hnt.exists_ne u
  have hq := faceFamily_mu_normalize (μ := μ) hu.1
  have hrq := faceFamily_r_normalize hu
  have hq' := faceFamily_mu_normalize (μ := μ) hu'.1
  have hrq' := faceFamily_r_normalize hu'
  have hqne : (μ.1 u)⁻¹ • u ≠ (μ.1 u')⁻¹ • u' := fun h =>
    hne (faceFamily_normalize_inj hu'.1 hu.1 h.symm)
  generalize hqdef : (μ.1 u)⁻¹ • u = q at hq hrq hqne
  generalize hqdef' : (μ.1 u')⁻¹ • u' = q' at hq' hrq' hqne
  let t : ℕ → ℝ := fun n => 1 / 2 * (1 / ((n : ℝ) + 1))
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have ht1 : ∀ n, t n < 1 := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    simp only [t]
    linarith
  have htlim : Tendsto t atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at this
    exact this
  let p : ℕ → Plane := fun n => (1 - t n) • q + t n • q'
  have hp : ∀ n, μ.1 (p n) = 1 ∧ r (p n) = 1 ∧ supportSet μ (p n) = {r} := fun n =>
    faceFamily_supportSet_combo hr hq hrq hq' hrq' hqne (sub_pos.2 (ht1 n)) (ht0 n) (by ring)
  have hw : ∀ n, ‖p n‖⁻¹ • p n ∈ AhlbergHoffman.contactArc μ r ∧
      (μ.1 (‖p n‖⁻¹ • p n))⁻¹ • (‖p n‖⁻¹ • p n) = p n := fun n =>
    faceFamily_normalize_mem (hp n).1 (hp n).2.1
  refine ⟨fun n => ‖p n‖⁻¹ • p n, fun n => ?_, ?_⟩
  · have hS := (hw n).1
    have hsup : supportSet μ ((μ.1 (‖p n‖⁻¹ • p n))⁻¹ • (‖p n‖⁻¹ • p n)) = {r} := by
      rw [(hw n).2]
      exact (hp n).2.2
    exact ⟨hS, (faceFamily_isSmooth_iff hr hS).2 hsup, hsup⟩
  · have hplim : Tendsto p atTop (𝓝 q) := by
      have h1 : Tendsto (fun n => 1 - t n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htlim
      have := (h1.smul_const q).add (htlim.smul_const q')
      simpa using this
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hq
    have hwlim : Tendsto (fun n => ‖p n‖⁻¹ • p n) atTop (𝓝 (‖q‖⁻¹ • q)) :=
      (hplim.norm.inv₀ (norm_ne_zero_iff.2 hq0)).smul hplim
    obtain ⟨hn1, hn2⟩ := faceFamily_normalize_mem hq hrq
    have hqu : ‖q‖⁻¹ • q = u := by
      refine faceFamily_normalize_inj (μ := μ) hn1.1 hu.1 ?_
      rw [hn2, hqdef]
    rwa [hqu] at hwlim

/-- The smooth cover, given a smooth point of the arc and approximation of the nonsmooth points. -/
theorem faceFamily_cover {μ : PlaneNorm} {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r) {v : Plane}
    (hv : v ∈ AhlbergHoffman.contactArc μ r) (hvs : IsSmoothDirection μ v)
    (happrox : ∀ u ∈ AhlbergHoffman.contactArc μ r, ¬ IsSmoothDirection μ u →
      ∃ w : ℕ → Plane, (∀ n, IsSmoothDirection μ (w n) ∧
        supportSet μ ((μ.1 (w n))⁻¹ • w n) = {r}) ∧ Tendsto w atTop (𝓝 u)) :
    ∃ (v : Plane) (K : ℕ → Set Plane), v ∈ AhlbergHoffman.contactArc μ r ∧ IsSmoothDirection μ v ∧
      (∀ j, IsCompact (K j) ∧ v ∈ K j ∧ ∀ u ∈ K j, IsSmoothDirection μ u ∧
        supportSet μ ((μ.1 u)⁻¹ • u) = {r}) ∧
      (∀ u ∈ AhlbergHoffman.contactArc μ r, IsSmoothDirection μ u → ∃ j, u ∈ K j) ∧
      ∀ u ∈ AhlbergHoffman.contactArc μ r, ¬ IsSmoothDirection μ u → ∃ w : ℕ → Plane,
        (∀ n, IsSmoothDirection μ (w n) ∧ supportSet μ ((μ.1 (w n))⁻¹ • w n) = {r}) ∧
        Tendsto w atTop (𝓝 u) := by
  set N : Set Plane := {u | u ∈ AhlbergHoffman.contactArc μ r ∧ ¬ IsSmoothDirection μ u} with hN
  have hNclosed : IsClosed N := (faceFamily_nonsmooth_finite hr).isClosed
  let K : ℕ → Set Plane := fun j =>
    {v} ∪ (AhlbergHoffman.contactArc μ r ∩ ⋂ w ∈ N, {u | 1 / ((j : ℝ) + 1) ≤ dist u w})
  refine ⟨v, K, hv, hvs, fun j => ⟨?_, Or.inl rfl, ?_⟩, ?_, happrox⟩
  · refine isCompact_singleton.union ?_
    refine (AhlbergHoffman.Convex.isCompact_contactArc (μ := μ.1) r).inter_right ?_
    exact isClosed_biInter fun w _ => isClosed_le continuous_const
      (continuous_id.dist continuous_const)
  · intro u hu
    have hsm : IsSmoothDirection μ u := by
      rcases hu with hu | ⟨hu, hu2⟩
      · rw [mem_singleton_iff.1 hu]
        exact hvs
      · by_contra hns
        have h0 : 1 / ((j : ℝ) + 1) ≤ dist u u := mem_iInter₂.1 hu2 u ⟨hu, hns⟩
        rw [dist_self] at h0
        have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        linarith
    have huS : u ∈ AhlbergHoffman.contactArc μ r := by
      rcases hu with hu | ⟨hu, -⟩
      · rw [mem_singleton_iff.1 hu]
        exact hv
      · exact hu
    exact ⟨hsm, (faceFamily_isSmooth_iff hr huS).1 hsm⟩
  · intro u hu hus
    have hunot : u ∉ N := fun h => h.2 hus
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hNclosed.isOpen_compl u hunot
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    refine ⟨j, Or.inr ⟨hu, mem_iInter₂.2 fun w hw => ?_⟩⟩
    show 1 / ((j : ℝ) + 1) ≤ dist u w
    by_contra hlt
    push Not at hlt
    have hwball : w ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    exact hball hwball hw

end AhlbergHoffman.A2.Prescribed
