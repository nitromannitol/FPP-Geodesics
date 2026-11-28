/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Cat
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.ArcLemmas
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Face
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Line
public import AhlbergHoffman.A2.PartB.Planar.Cross
/-!
# The cycle around a box and the contradiction

The configuration of the west-ray lemma, with all angles in a rotated frame `z ↦ w * cc z`:
`U` leaves the box `K_n` at `U kP` clockwise of the exit `L kL` of `L`, then a vertex `q` of `L` lies
in the south cone, and a west staircase `W` leaves `K_n` at `W kn`. The cycle `U` from `U kP` to the
sup norm `S`, the clockwise boundary of `K_S` to the staircase, the staircase down to `K_n`, and the
clockwise boundary of `K_n` back to `U kP` separates the exit of `L` from infinity.
-/
@[expose] public section
open Complex Real AhlbergHoffman AhlbergHoffman.Planar
namespace AhlbergHoffman.A2.PartB.Late

theorem false_of_west_config {w : ℂ} (hw : w ≠ 0) {n S : ℤ} (hn : 1 ≤ n) (hnS : n < S)
    {U : ℕ → ℤ × ℤ} (hU : Planar.IsRay squareLattice U) {kP : ℕ}
    (hUP : nrm (U kP) = n) (hUgt : ∀ k, kP < k → n < nrm (U k))
    (hUang : ∀ k, kP ≤ k → -(π / 12) < psi w (U k) ∧ psi w (U k) < π / 2 + π / 12)
    {L : ℕ → ℤ × ℤ} (hL : Planar.IsRay squareLattice L) {kL m : ℕ} (hm : 0 < m)
    (hLP : nrm (L kL) = n) (hLgt : ∀ k, kL < k → n < nrm (L k))
    (hLS : ∀ k, k ≤ kL + m → nrm (L k) < S)
    (hLang : ∀ k, kL ≤ k → -(π / 2) - π / 12 < psi w (L k) ∧ psi w (L k) < π / 12)
    (hord : psi w (U kP) < psi w (L kL))
    (hq : (w * cc (L (kL + m))).im ≤ -|(w * cc (L (kL + m))).re|)
    (hdis : ∀ k j, kL ≤ k → kP ≤ j → L k ≠ U j)
    {u₀ u₁ : ℤ × ℤ} (hu₀ : IsUnitStep u₀) (hu₁ : IsUnitStep u₁)
    (hdot : 0 ≤ u₀.1 * u₁.1 + u₀.2 * u₁.2) {kn kW : ℕ} (hkW : kn < kW)
    (hWn : nrm (stairRay 0 u₀ u₁ kn) = n) (hWgt : ∀ k, kn < k → n < nrm (stairRay 0 u₀ u₁ k))
    (hWS : nrm (stairRay 0 u₀ u₁ kW) = S)
    (hWlt : ∀ k, kn ≤ k → k < kW → nrm (stairRay 0 u₀ u₁ k) < S)
    (hWc : ∀ k, kn ≤ k →
      (w * cc (stairRay 0 u₀ u₁ k)).re + |(w * cc (stairRay 0 u₀ u₁ k)).im| < 0)
    {e : ℤ × ℤ} (he : IsUnitStep e) (hec : (w * cc e).im ≤ -|(w * cc e).re|) : False := by
  have hp := Real.pi_pos
  have hnpos : 0 < n := by omega
  have hSpos : 0 < S := by omega
  set W : ℕ → ℤ × ℤ := stairRay 0 u₀ u₁ with hWdef
  have hWray : Planar.IsRay squareLattice W := isRay_stairRay hu₀ hu₁ hdot
  have hWabs : ∀ k, kn ≤ k → 3 * π / 4 < |psi w (W k)| := fun k hk =>
    three_pi_div_four_lt_abs_arg (hWc k hk)
  obtain ⟨kS, hkS, hUS, hUlt⟩ := exists_first_eq hU (S := S) (k₀ := kP) (by rw [hUP]; exact hnS)
  -- the dart direction
  set a : ℤ × ℤ := (n * e.1, n * e.2) with ha
  have hanrm : nrm a = n := nrm_smul_unit he n (by omega)
  have hacone : (w * cc a).im ≤ -|(w * cc a).re| := cone_smul hec n (by omega)
  have hene : w * cc e ≠ 0 := by
    refine mul_ne_zero hw (cc_ne_zero_of_closedBox (r := 1) one_pos ?_)
    have : nrm e = 1 := by simpa using nrm_smul_unit he 1 (by omega)
    exact (box_of_nrm this).2
  have hpsiP : -(3 * π / 4) ≤ psi w a ∧ psi w a ≤ -(π / 4) := by
    have h1 : psi w a = (w * cc e).arg := by
      unfold psi
      rw [ha, cc_smul_unit]
      have : ((n : ℤ) : ℂ) = ((n : ℝ) : ℂ) := by simp
      rw [this, Complex.arg_real_mul _ (by exact_mod_cast hnpos : (0 : ℝ) < n)]
    rw [h1]
    exact arg_mem_south_cone hene hec
  have hUlo : psi w (U kP) < π / 12 := lt_trans hord (hLang kL le_rfl).2
  obtain ⟨s₀', L₁, hL₁pos, hL₁lt, hs₀', hsw', hnotL, ie, hie, hiea⟩ :=
    inner_arc hw hnpos (pU := U kP) (wn := W kn) (pL := L kL) (P := a) hUP hWn hLP hanrm
      ⟨(hUang kP le_rfl).1, hUlo⟩ ⟨hord, (hLang kL le_rfl).2⟩ (hWabs kn le_rfl) hpsiP
  obtain ⟨s₁', L₃, hL₃lt, hs₁', hs₂', hnocone⟩ :=
    outer_arc hw hSpos (wS := W kW) (uS := U kS) hWS hUS (hWabs kW hkW.le) (hUang kS hkS.le)
  -- the four pieces of the cycle
  have hsq : ∀ {r : ℤ} (hr : 0 < r) {i j : ℤ} {L : ℤ}, 0 ≤ i → i ≤ L → 0 ≤ j → j ≤ L → L < 8 * r →
      ∀ s : ℤ, sqPt r (s + i) = sqPt r (s + j) → i = j := by
    intro r hr i j L hi hiL hj hjL hL s h
    rcases le_total i j with hij | hij
    · have := sqPt_inj hr (s := s + i) (s' := s + j) (by omega) (by omega) h
      omega
    · have := sqPt_inj hr (s := s + j) (s' := s + i) (by omega) (by omega) h.symm
      omega
  have hcyc := exists_cycle_cat4 (f₁ := fun i : ℕ => sqPt n (s₀' + i))
    (f₂ := fun j : ℕ => W (kn + j)) (f₃ := fun i : ℕ => sqPt S (s₁' + i))
    (f₄ := fun j : ℕ => U (kS - j)) (l₁ := L₁) (l₂ := kW - kn) (l₃ := L₃) (l₄ := kS - kP)
    ?a1 ?a2 ?a3 ?a4 ?i1 ?i2 ?i3 ?i4 ?d12 ?d13 ?d14 ?d23 ?d24 ?d34 ?j12 ?j23 ?j34 ?j41 ?hL
  case a1 =>
    intro i _
    have := sqPt_adj hnpos (s₀' + (i : ℤ))
    rw [show s₀' + (i : ℤ) + 1 = s₀' + ((i + 1 : ℕ) : ℤ) by push_cast; ring] at this
    exact this
  case a2 => intro i _; exact stairRay_adj hu₀ hu₁ (kn + i)
  case a3 =>
    intro i _
    have := sqPt_adj hSpos (s₁' + (i : ℤ))
    rw [show s₁' + (i : ℤ) + 1 = s₁' + ((i + 1 : ℕ) : ℤ) by push_cast; ring] at this
    exact this
  case a4 =>
    intro i hi
    have := (hU.adj (kS - (i + 1))).symm
    rwa [show kS - (i + 1) + 1 = kS - i by omega] at this
  case i1 =>
    intro i j hi hiL hj hjL h
    have := hsq hnpos (i := i) (j := j) (L := L₁) (by omega) (by omega) (by omega) (by omega) hL₁lt
      s₀' h
    omega
  case i2 =>
    intro i j _ _ _ _ h
    have := hWray.injective h
    omega
  case i3 =>
    intro i j hi hiL hj hjL h
    have := hsq hSpos (i := i) (j := j) (L := L₃) (by omega) (by omega) (by omega) (by omega) hL₃lt
      s₁' h
    omega
  case i4 =>
    intro i j _ hi _ hj h
    have := hU.injective h
    omega
  case d12 =>
    intro i j hi hiL hj hjL h
    have h1 := congrArg nrm h
    simp only [sqPt_nrm hnpos] at h1
    have := hWgt (kn + j) (by omega)
    omega
  case d13 =>
    intro i j hi hiL hj hjL h
    have h1 := congrArg nrm h
    simp only [sqPt_nrm hnpos, sqPt_nrm hSpos] at h1
    omega
  case d14 =>
    intro i j hi hiL hj hjL h
    by_cases hjl : j = kS - kP
    · subst hjl
      rw [show kS - (kS - kP) = kP by omega, ← hs₀'] at h
      have h2 : sqPt n (s₀' + (i : ℤ)) = sqPt n (s₀' + ((0 : ℕ) : ℤ)) := by simpa using h
      have := hsq hnpos (i := i) (j := 0) (L := L₁) (by omega) (by omega) (by omega) (by omega)
        hL₁lt s₀' h2
      omega
    · have := hUgt (kS - j) (by omega)
      have h1 := congrArg nrm h
      rw [sqPt_nrm hnpos] at h1
      omega
  case d23 =>
    intro i j hi hiL hj hjL h
    by_cases hil : i = kW - kn
    · subst hil
      rw [show kn + (kW - kn) = kW by omega, ← hs₁'] at h
      have h2 : sqPt S (s₁' + (j : ℤ)) = sqPt S (s₁' + ((0 : ℕ) : ℤ)) := by simpa using h.symm
      have := hsq hSpos (i := j) (j := 0) (L := L₃) (by omega) (by omega) (by omega) (by omega)
        hL₃lt s₁' h2
      omega
    · have := hWlt (kn + i) (by omega) (by omega)
      have h1 := congrArg nrm h
      rw [sqPt_nrm hSpos] at h1
      omega
  case d24 =>
    intro i j hi hiL hj hjL h
    have h1 := hWabs (kn + i) (by omega)
    have h2 := hUang (kS - j) (by omega)
    rw [h] at h1
    rcases lt_abs.mp h1 with h3 | h3 <;> linarith [h2.1, h2.2]
  case d34 =>
    intro i j hi hiL hj hjL h
    have := hUlt (kS - j) (by omega) (by omega)
    have h1 := congrArg nrm h
    rw [sqPt_nrm hSpos] at h1
    omega
  case j12 => exact hsw'
  case j23 =>
    show W (kn + (kW - kn)) = sqPt S (s₁' + ((0 : ℕ) : ℤ))
    rw [show kn + (kW - kn) = kW by omega]; simpa using hs₁'.symm
  case j34 => simpa using hs₂'
  case j41 =>
    show U (kS - (kS - kP)) = sqPt n (s₀' + ((0 : ℕ) : ℤ))
    rw [show kS - (kS - kP) = kP by omega]; simpa using hs₀'.symm
  case hL => omega
  obtain ⟨c, hc, hdart, hsupp⟩ := hcyc
  -- the cycle lies in the box of sup norm `S`, outside the box of sup norm `n`
  have hnrm_le : ∀ v ∈ c.support, nrm v ≤ S := by
    intro v hv
    rcases hsupp v hv with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [sqPt_nrm hnpos]; omega
    · by_cases hjl : kn + j < kW
      · exact (hWlt _ (by omega) hjl).le
      · rw [show kn + j = kW by omega, hWS]
    · rw [sqPt_nrm hSpos]
    · by_cases hjl : kS - j = kS
      · rw [hjl, hUS]
      · exact (hUlt _ (by omega) (by omega)).le
  have hnrm_ge : ∀ v ∈ c.support, n ≤ nrm v := by
    intro v hv
    rcases hsupp v hv with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [sqPt_nrm hnpos]
    · by_cases hjl : j = 0
      · subst hjl; simp only [add_zero]; omega
      · have := hWgt (kn + j) (by omega); omega
    · rw [sqPt_nrm hSpos]; omega
    · by_cases hjl : kS - j = kP
      · rw [hjl]; omega
      · have := hUgt (kS - j) (by omega); omega
  -- points of the south cone outside the box of sup norm `n` are off the cycle
  have hcone_avoid : ∀ z : ℤ × ℤ, n < nrm z → (w * cc z).im ≤ -|(w * cc z).re| →
      z ∉ c.support := by
    intro z hz hcone hmem
    have hz0 : w * cc z ≠ 0 :=
      mul_ne_zero hw (cc_ne_zero_of_closedBox (r := nrm z) (by omega) (box_of_nrm rfl).2)
    rcases hsupp z hmem with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [sqPt_nrm hnpos] at hz; omega
    · have := hWc (kn + j) (by omega)
      linarith [neg_le_abs (w * cc (W (kn + j))).im, neg_abs_le (w * cc (W (kn + j))).re]
    · exact hnocone i hi hcone
    · have h1 := (arg_mem_south_cone hz0 hcone).2
      have h2 := hUang (kS - j) (by omega)
      change psi w (U (kS - j)) ≤ -(π / 4) at h1
      linarith [h2.1]
  -- the dart and its outer face
  obtain ⟨hd, hadj_ab⟩ : (a, sqPt n (s₀' + ((ie + 1 : ℕ) : ℤ))) ∈ c.darts.map (·.toProd) ∧
      squareLattice.Adj a (sqPt n (s₀' + ((ie + 1 : ℕ) : ℤ))) := by
    refine ⟨?_, ?_⟩
    · have := hdart ie hie
      rwa [hiea] at this
    · have := sqPt_adj hnpos (s₀' + (ie : ℤ))
      rw [hiea] at this
      rwa [show s₀' + (ie : ℤ) + 1 = s₀' + ((ie + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hbn : nrm (sqPt n (s₀' + ((ie + 1 : ℕ) : ℤ))) = n := sqPt_nrm hnpos _
  have hfo := face_outer hn he ha hadj_ab hbn
  obtain ⟨s, hs, hos⟩ : ∃ s, (s = leftFace a (sqPt n (s₀' + ((ie + 1 : ℕ) : ℤ))) ∨
      s = rightFace a (sqPt n (s₀' + ((ie + 1 : ℕ) : ℤ)))) ∧ ∃ i, face (a + e) i = s := by
    rcases hfo with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨_, Or.inl rfl, i, hi⟩
    · exact ⟨_, Or.inr rfl, i, hi⟩
  have hoeq : a + e = ((n + 1) * e.1, (n + 1) * e.2) := by
    ext <;> simp [ha] <;> ring
  have ho : nrm (a + e) = n + 1 := by rw [hoeq]; exact nrm_smul_unit he (n + 1) (by omega)
  have hocone : (w * cc (a + e)).im ≤ -|(w * cc (a + e)).re| := by
    rw [hoeq]; exact cone_smul hec (n + 1) (by omega)
  -- the outward walk from the dart
  obtain ⟨Q₀, hQ₀s⟩ := exists_line_walk (z := a + e) he (S + 1).toNat
  have hQ₀ : ∀ v ∈ Q₀.support, v ∉ c.support := by
    intro v hv
    obtain ⟨t, -, rfl⟩ := hQ₀s v hv
    refine hcone_avoid _ ?_ (cone_lineFn hocone hec t)
    have := (nrm_lineFn hw he hocone hec t).1
    omega
  have hx₀ : lineFn (a + e) e (S + 1).toNat ∉ Set.Icc ((-S, -S) : ℤ × ℤ) (S, S) := by
    refine not_mem_Icc_of_lt_nrm ?_
    have := (nrm_lineFn hw he hocone hec (S + 1).toNat).2
    omega
  -- the walk of `L` from its exit to `q`
  obtain ⟨γ, hγs⟩ := exists_seq_walk (f := L) hL.adj kL m
  have hγ : ∀ v ∈ γ.support, v ∉ c.support := by
    intro v hv hmem
    obtain ⟨j, hj, rfl⟩ := hγs v hv
    have hLj := hLang (kL + j) (by omega)
    rcases hsupp _ hmem with ⟨i, hi, hEq⟩ | ⟨j', hj', hEq⟩ | ⟨i, hi, hEq⟩ | ⟨j', hj', hEq⟩
    · by_cases hj0 : j = 0
      · subst hj0
        exact hnotL i hi (by simpa using hEq)
      · have h1 := hLgt (kL + j) (by omega)
        rw [← hEq, sqPt_nrm hnpos] at h1
        omega
    · have h1 := hWabs (kn + j') (by omega)
      rw [hEq] at h1
      rcases lt_abs.mp h1 with h3 | h3 <;> linarith [hLj.1, hLj.2]
    · have h1 := hLS (kL + j) (by omega)
      rw [← hEq, sqPt_nrm hSpos] at h1
      omega
    · exact hdis (kL + j) (kS - j') (by omega) (by omega) hEq.symm
  -- the outward walk from `q`
  obtain ⟨Q, hQs⟩ := exists_line_walk (z := L (kL + m)) he (S + 1).toNat
  have hqn : n < nrm (L (kL + m)) := hLgt (kL + m) (by omega)
  have hQ : ∀ v ∈ Q.support, v ∉ c.support := by
    intro v hv
    obtain ⟨t, -, rfl⟩ := hQs v hv
    refine hcone_avoid _ ?_ (cone_lineFn hq hec t)
    have := (nrm_lineFn hw he hq hec t).1
    omega
  have hx₁ : lineFn (L (kL + m)) e (S + 1).toNat ∉ Set.Icc ((-S, -S) : ℤ × ℤ) (S, S) := by
    refine not_mem_Icc_of_lt_nrm ?_
    have := (nrm_lineFn hw he hq hec (S + 1).toNat).2
    omega
  exact false_of_cycle_around_box hc hn (fun v hv => mem_Icc_of_nrm_le (hnrm_le v hv))
    (fun v hv => hnrm_ge v hv) hd hanrm hbn hs hos ho Q₀ hQ₀ hx₀ hLP γ hγ Q hQ hx₁

end AhlbergHoffman.A2.PartB.Late
