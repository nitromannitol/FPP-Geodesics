/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Arcs
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Face
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Cat
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Line
public import AhlbergHoffman.A2.PartB.Planar.Cross
/-!
# The cycle around a box and the contradiction, with general angle windows

The ray `U` leaves the box `K_n` at `U kP` clockwise of the exit `L kL` of `L`; a vertex `q` of `L`
has an escape walk `Q` to infinity in the angular window `[-π + e₂, α]`, below the angles of `U`, and
a boundary vertex `a` of `K_n` in the same window has an escape walk `Q₀` from its outer neighbour.
A ray `W` in the west cone leaves `K_n` at `W kn`. The cycle `U` from `U kP` to the sup norm `S`, the
clockwise boundary of `K_S` to the west ray, the west ray down to `K_n`, and the clockwise boundary
of `K_n` back to `U kP` separates the exit of `L` from infinity.
-/
@[expose] public section
open Complex Real AhlbergHoffman AhlbergHoffman.Planar
namespace AhlbergHoffman.A2.PartB.Late

theorem false_of_config {w : ℂ} (hw : w ≠ 0) {e₁ e₂ α : ℝ} (h12 : e₁ < e₂) (hα : -π + e₂ ≤ α)
    {n S : ℤ} (hn : 1 ≤ n) (hnS : n < S)
    {U : ℕ → ℤ × ℤ} (hU : Planar.IsRay squareLattice U) {kP : ℕ}
    (hUP : nrm (U kP) = n) (hUgt : ∀ k, kP < k → n < nrm (U k))
    (hUang : ∀ k, kP ≤ k → α < psi w (U k) ∧ psi w (U k) ≤ π - e₂)
    {L : ℕ → ℤ × ℤ} (hL : Planar.IsRay squareLattice L) {kL m : ℕ}
    (hLP : nrm (L kL) = n) (hLgt : ∀ k, kL < k → n < nrm (L k))
    (hLS : ∀ k, k ≤ kL + m → nrm (L k) < S)
    (hLang : ∀ k, kL ≤ k → -π + e₂ ≤ psi w (L k) ∧ psi w (L k) ≤ π - e₂)
    (hord : psi w (U kP) < psi w (L kL))
    (hdis : ∀ k j, kL ≤ k → kP ≤ j → L k ≠ U j)
    {W : ℕ → ℤ × ℤ} (hWray : Planar.IsRay squareLattice W) {kn kW : ℕ} (hkW : kn < kW)
    (hWn : nrm (W kn) = n) (hWgt : ∀ k, kn < k → n < nrm (W k)) (hWS : nrm (W kW) = S)
    (hWlt : ∀ k, kn ≤ k → k < kW → nrm (W k) < S)
    (hWc : ∀ k, kn ≤ k → π - e₁ < |psi w (W k)|)
    {a u : ℤ × ℤ} (hu : IsUnitStep u) (ha : nrm a = n) (hau : nrm (a + u) = n + 1)
    (haψ : -π + e₂ ≤ psi w a ∧ psi w a ≤ α)
    {x₀ : ℤ × ℤ} (Q₀ : squareLattice.Walk (a + u) x₀)
    (hQ₀ : ∀ v ∈ Q₀.support, n < nrm v ∧ -π + e₂ ≤ psi w v ∧ psi w v ≤ α)
    (hx₀ : x₀ ∉ Set.Icc ((-S, -S) : ℤ × ℤ) (S, S))
    {x₁ : ℤ × ℤ} (Q : squareLattice.Walk (L (kL + m)) x₁)
    (hQ : ∀ v ∈ Q.support, n < nrm v ∧ -π + e₂ ≤ psi w v ∧ psi w v ≤ α)
    (hx₁ : x₁ ∉ Set.Icc ((-S, -S) : ℤ × ℤ) (S, S)) : False := by
  have hp := Real.pi_pos
  have hnpos : 0 < n := by omega
  have hSpos : 0 < S := by omega
  have hαU : α < π - e₂ := lt_of_lt_of_le (hUang kP le_rfl).1 (hUang kP le_rfl).2
  obtain ⟨kS, hkS, hUS, hUlt⟩ := exists_first_eq hU (S := S) (k₀ := kP) (by rw [hUP]; exact hnS)
  obtain ⟨s₀', L₁, hL₁pos, hL₁lt, hs₀', hsw', hnotL, ie, hie, hiea⟩ :=
    inner_arc' hw hnpos (pU := U kP) (wn := W kn) (pL := L kL) (P := a) h12 hUP hWn hLP ha
      ⟨(hUang kP le_rfl).1, (hUang kP le_rfl).2⟩ ⟨hord, (hLang kL le_rfl).2⟩ (hWc kn le_rfl) haψ
  obtain ⟨s₁', L₃, hL₃lt, hs₁', hs₂', hnocone⟩ :=
    outer_arc' hw hSpos (wS := W kW) (uS := U kS) h12 hWS hUS (hWc kW hkW.le)
      (hUang kS hkS.le) hα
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
  case a2 => intro i _; exact hWray.adj (kn + i)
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
    have h1 := hWc (kn + i) (by omega)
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
  -- points of the escape window outside the box of sup norm `n` are off the cycle
  have hgood : ∀ z : ℤ × ℤ, n < nrm z → -π + e₂ ≤ psi w z → psi w z ≤ α → z ∉ c.support := by
    intro z hz h1 h2 hmem
    rcases hsupp z hmem with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · rw [sqPt_nrm hnpos] at hz; omega
    · have := hWc (kn + j) (by omega)
      rcases lt_abs.mp this with h3 | h3 <;> linarith
    · exact hnocone i hi ⟨h1, h2⟩
    · have := (hUang (kS - j) (by omega)).1
      linarith
  have hQ₀c : ∀ v ∈ Q₀.support, v ∉ c.support := fun v hv =>
    hgood v (hQ₀ v hv).1 (hQ₀ v hv).2.1 (hQ₀ v hv).2.2
  have hQc : ∀ v ∈ Q.support, v ∉ c.support := fun v hv =>
    hgood v (hQ v hv).1 (hQ v hv).2.1 (hQ v hv).2.2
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
    · have h1 := hWc (kn + j') (by omega)
      rw [hEq] at h1
      rcases lt_abs.mp h1 with h3 | h3 <;> linarith [hLj.1, hLj.2]
    · have h1 := hLS (kL + j) (by omega)
      rw [← hEq, sqPt_nrm hSpos] at h1
      omega
    · exact hdis (kL + j) (kS - j') (by omega) (by omega) hEq.symm
  -- the dart
  have hsq' : ∀ {i j : ℤ}, 0 ≤ i → i ≤ L₁ → 0 ≤ j → j ≤ L₁ →
      sqPt n (s₀' + i) = sqPt n (s₀' + j) → i = j := by
    intro i j hi hiL hj hjL h
    rcases le_total i j with hij | hij
    · have := sqPt_inj hnpos (s := s₀' + i) (s' := s₀' + j) (by omega) (by omega) h
      omega
    · have := sqPt_inj hnpos (s := s₀' + j) (s' := s₀' + i) (by omega) (by omega) h.symm
      omega
  have hbox : ∀ v ∈ c.support, v ∈ Set.Icc ((-S, -S) : ℤ × ℤ) (S, S) := fun v hv =>
    mem_Icc_of_nrm_le (hnrm_le v hv)
  obtain ⟨a', b', hd, ha', hb', s, hs, hos⟩ : ∃ a' b' : ℤ × ℤ,
      (a', b') ∈ c.darts.map (·.toProd) ∧ nrm a' = n ∧ nrm b' = n ∧ ∃ s,
      (s = leftFace a' b' ∨ s = rightFace a' b') ∧ ∃ i, face (a + u) i = s := by
    have hpa : sqPt n (s₀' + (ie : ℤ)) = a := hiea
    have hpb : nrm (sqPt n (s₀' + ((ie + 1 : ℕ) : ℤ))) = n := sqPt_nrm hnpos _
    have hadj1 : squareLattice.Adj a (sqPt n (s₀' + ((ie + 1 : ℕ) : ℤ))) := by
      have := sqPt_adj hnpos (s₀' + (ie : ℤ))
      rw [hpa] at this
      rwa [show s₀' + (ie : ℤ) + 1 = s₀' + ((ie + 1 : ℕ) : ℤ) by push_cast; ring] at this
    by_cases hbu : sqPt n (s₀' + ((ie + 1 : ℕ) : ℤ)) = a - u
    · -- use the dart ending at `a`
      have hie0 : 0 < ie := by
        rcases Nat.eq_zero_or_pos ie with h0 | h0
        · exfalso
          subst h0
          have : psi w (U kP) = psi w a := by
            rw [← hpa, ← hs₀']; simp
          linarith [(hUang kP le_rfl).1, haψ.2]
        · exact h0
      have hpa' : sqPt n (s₀' + ((ie - 1 : ℕ) : ℤ)) ≠ a - u := by
        intro h
        have := hsq' (i := ((ie - 1 : ℕ) : ℤ)) (j := ((ie + 1 : ℕ) : ℤ)) (by omega) (by omega)
          (by omega) (by omega) (h.trans hbu.symm)
        omega
      have hadj2 : squareLattice.Adj (sqPt n (s₀' + ((ie - 1 : ℕ) : ℤ))) a := by
        have := sqPt_adj hnpos (s₀' + ((ie - 1 : ℕ) : ℤ))
        rw [show s₀' + ((ie - 1 : ℕ) : ℤ) + 1 = s₀' + (ie : ℤ) by omega, hpa] at this
        exact this
      refine ⟨sqPt n (s₀' + ((ie - 1 : ℕ) : ℤ)), a, ?_, sqPt_nrm hnpos _, ha, ?_⟩
      · have := hdart (ie - 1) (by omega)
        rw [show ie - 1 + 1 = ie by omega] at this
        rwa [hpa] at this
      · rcases face_outer_end hu hadj2 hpa' with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact ⟨_, Or.inl rfl, i, hi⟩
        · exact ⟨_, Or.inr rfl, i, hi⟩
    · refine ⟨a, sqPt n (s₀' + ((ie + 1 : ℕ) : ℤ)), ?_, ha, hpb, ?_⟩
      · have := hdart ie hie
        rwa [hiea] at this
      · rcases face_outer' hu hadj1 hbu with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact ⟨_, Or.inl rfl, i, hi⟩
        · exact ⟨_, Or.inr rfl, i, hi⟩
  exact false_of_cycle_around_box hc hn hbox (fun v hv => hnrm_ge v hv) hd ha' hb' hs hos hau
    Q₀ hQ₀c hx₀ hLP γ hγ Q hQc hx₁

end AhlbergHoffman.A2.PartB.Late
