/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Excess.Basic
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartD.Obligations.EndpointFlow
public import AhlbergHoffman.Infra.Shape.Radial
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The inf-sup formula and Borel measurability of the cylinder excess

For a vertex `z`, a root `x` and a finite path `P₁` from `x` let `C = Cyl_x(P₁)`.

* `iSup_cyl_ofReal_rayExcess_eq_iInf_iSup`: `sup_{ρ ∈ C} (excess of z over ρ)` equals the infimum over `k`
  of the supremum, over the paths `Q` of length `|P₁| + k` extending `P₁` with `Cyl_x(Q) ≠ ∅`, of
  `T(x, z) + T(z, Q_end) - T(x, Q_end)`. The proof exchanges `sup` and `inf` over the compact set `C`
  (`iSup_iInf_eq_iInf_iSup_of_compact`).
* `measurable_iSup_cyl_ofReal_rayExcess`: the left side is Borel in the configuration (the right side is
  a countable `inf` and `sup` of Borel functions).
* `measurable_iSup_cyl_rayExcess`: the `EReal`-valued supremum is Borel (it is `⊥` off the Borel event
  `Cyl_x(P₁) ≠ ∅`, the coercion of the `ℝ≥0∞` supremum on it).
* `measurable_iSup_iSup_cyl_rayExcess`: a supremum over `m` of such suprema at a Borel family of
  vertices `G ω x m` is Borel.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartD

namespace AhlbergHoffman.A2.PartE

/-! ### Topology of a prefix cylinder -/

/-- The prefix condition of a cylinder is a closed condition in the product topology. -/
private theorem excessMeas_isClosed_prefix (P : List (ℤ × ℤ)) :
    IsClosed {ρ : ℕ → ℤ × ℤ | ∀ i (hi : i < P.length), ρ (i + 1) = P[i]} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun hi =>
    isClosed_eq (continuous_apply (i + 1)) continuous_const

/-- A prefix cylinder is compact (a closed subset of the compact space of rays). -/
private theorem excessMeas_isCompact_cyl (ω : Config) (x : ℤ × ℤ) (P : List (ℤ × ℤ)) :
    IsCompact (cyl ω x P) :=
  (PartA.isCompact_rays ω x).inter_right (excessMeas_isClosed_prefix P)

/-! ### Bookkeeping of the end of a path of a cylinder -/

/-- The last vertex of `x :: Q` is the vertex `ρ_{|Q|}` of any ray `ρ` of the cylinder of `Q`. -/
private theorem excessMeas_getLast_cons {ω : Config} {x : ℤ × ℤ} {Q : List (ℤ × ℤ)}
    {ρ : ℕ → ℤ × ℤ} (hρ : ρ ∈ cyl ω x Q) (h : x :: Q ≠ []) : (x :: Q).getLast h = ρ Q.length := by
  rw [List.getLast_eq_getElem]
  cases hQ : Q.length with
  | zero =>
    have hQ' : Q = [] := List.length_eq_zero_iff.1 hQ
    subst hQ'
    simpa using hρ.1.1.symm
  | succ i =>
    have hi : i < Q.length := by omega
    simp only [List.length_cons, hQ, Nat.add_sub_cancel, List.getElem_cons_succ]
    simpa [hQ] using (hρ.2 i hi).symm

/-- The first `k` vertices of a ray of the cylinder of `P` extend `P` when `|P| ≤ k`. -/
private theorem excessMeas_prefix_pathPrefix {ω : Config} {x : ℤ × ℤ} {P : List (ℤ × ℤ)}
    {ρ : ℕ → ℤ × ℤ} (hρ : ρ ∈ cyl ω x P) {k : ℕ} (hk : P.length ≤ k) :
    P <+: pathPrefix ρ k := by
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp [hk]
  · rw [List.getElem_take, getElem_pathPrefix, hρ.2 i h1]

/-- A path `Q` extending `P` has a smaller cylinder. -/
private theorem excessMeas_mem_cyl_of_prefix {ω : Config} {x : ℤ × ℤ} {P Q : List (ℤ × ℤ)}
    {ρ : ℕ → ℤ × ℤ} (hPQ : P <+: Q) (hρ : ρ ∈ cyl ω x Q) : ρ ∈ cyl ω x P := by
  obtain ⟨t, rfl⟩ := hPQ
  exact cyl_append_subset ω x P t hρ

/-! ### The excess sequence along a cylinder -/

/-- The terms `T(x, z) + T(z, ρ_j) - T(x, ρ_j)` are nonnegative. -/
private theorem excessMeas_excessSeq_nonneg (ω : Config) (x z : ℤ × ℤ) (ρ : ℕ → ℤ × ℤ) (j : ℕ) :
    0 ≤ (passageTime ω x z : ℝ) + passageTime ω z (ρ j) - passageTime ω x (ρ j) := by
  have := R418.passageTime_tri ω x z (ρ j)
  linarith

/-- The excess of `z` over a ray is the infimum over `k` of the shifted excess sequence, in `ℝ≥0∞`. -/
private theorem excessMeas_ofReal_rayExcess_eq_iInf {ω : Config} {x : ℤ × ℤ} {ρ : ℕ → ℤ × ℤ}
    (hρ : ρ ∈ rays ω x) (z : ℤ × ℤ) (n : ℕ) :
    ENNReal.ofReal (rayExcess ω x z ρ) = ⨅ k : ℕ, ENNReal.ofReal ((passageTime ω x z : ℝ) +
      passageTime ω z (ρ (n + k)) - passageTime ω x (ρ (n + k))) := by
  have hanti : Antitone fun j : ℕ => ENNReal.ofReal ((passageTime ω x z : ℝ) +
      passageTime ω z (ρ j) - passageTime ω x (ρ j)) :=
    fun a b hab => ENNReal.ofReal_le_ofReal (antitone_excessSeq hρ z hab)
  have h1 : ENNReal.ofReal (rayExcess ω x z ρ) = ⨅ j : ℕ, ENNReal.ofReal ((passageTime ω x z : ℝ) +
      passageTime ω z (ρ j) - passageTime ω x (ρ j)) := by
    rw [rayExcess_eq_iInf hρ]
    exact Monotone.map_ciInf_of_continuousAt ENNReal.continuous_ofReal.continuousAt
      ENNReal.ofReal_mono ⟨0, by
        rintro _ ⟨j, rfl⟩
        exact excessMeas_excessSeq_nonneg ω x z ρ j⟩
  rw [h1, ← hanti.iInf_nat_add n]
  exact iInf_congr fun k => by rw [Nat.add_comm k n]

/-! ### The inf-sup formula (S2b) -/

/-- The supremum over the paths `Q` of length `|P₁| + k` of the cylinder is the supremum over the cylinder of
the `(|P₁| + k)`-th term of the excess sequence. -/
private theorem excessMeas_iSup_paths_eq (ω : Config) (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) (z : ℤ × ℤ)
    (k : ℕ) :
    (⨆ ρ ∈ cyl ω x P₁, ENNReal.ofReal ((passageTime ω x z : ℝ) +
        passageTime ω z (ρ (P₁.length + k)) - passageTime ω x (ρ (P₁.length + k)))) =
      ⨆ (Q : List (ℤ × ℤ)) (_ : Q.length = P₁.length + k ∧ P₁ <+: Q ∧ (cyl ω x Q).Nonempty),
        ENNReal.ofReal ((passageTime ω x z : ℝ) +
          passageTime ω z ((x :: Q).getLast (List.cons_ne_nil _ _)) -
          passageTime ω x ((x :: Q).getLast (List.cons_ne_nil _ _))) := by
  refine le_antisymm (iSup₂_le fun ρ hρ => ?_) (iSup₂_le fun Q hQ => ?_)
  · have hmem : ρ ∈ cyl ω x (pathPrefix ρ (P₁.length + k)) := mem_cyl_pathPrefix hρ.1 _
    have hlast := excessMeas_getLast_cons hmem (List.cons_ne_nil _ _)
    rw [length_pathPrefix] at hlast
    refine le_iSup₂_of_le (pathPrefix ρ (P₁.length + k))
      ⟨length_pathPrefix _ _, excessMeas_prefix_pathPrefix hρ (Nat.le_add_right _ _), ρ, hmem⟩ ?_
    rw [hlast]
  · obtain ⟨hlen, hpre, ρ, hρ⟩ := hQ
    have hlast := excessMeas_getLast_cons hρ (List.cons_ne_nil _ _)
    rw [hlen] at hlast
    refine le_iSup₂_of_le ρ (excessMeas_mem_cyl_of_prefix hpre hρ) ?_
    rw [hlast]

/-- **S2b.** The supremum over the rays of a cylinder of the excess of `z` is the infimum over `k` of the
supremum, over the paths `Q` of length `|P₁| + k` extending `P₁` with a nonempty cylinder, of the corresponding
term of the excess sequence at the end of `Q`. -/
theorem iSup_cyl_ofReal_rayExcess_eq_iInf_iSup (ω : Config) (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ))
    (z : ℤ × ℤ) :
    ⨆ ρ ∈ cyl ω x P₁, ENNReal.ofReal (rayExcess ω x z ρ) = ⨅ k : ℕ,
      ⨆ (Q : List (ℤ × ℤ)) (_ : Q.length = P₁.length + k ∧ P₁ <+: Q ∧ (cyl ω x Q).Nonempty),
        ENNReal.ofReal ((passageTime ω x z : ℝ) +
          passageTime ω z ((x :: Q).getLast (List.cons_ne_nil _ _)) -
          passageTime ω x ((x :: Q).getLast (List.cons_ne_nil _ _))) := by
  have h1 : (⨆ ρ ∈ cyl ω x P₁, ENNReal.ofReal (rayExcess ω x z ρ)) = ⨆ ρ ∈ cyl ω x P₁, ⨅ k : ℕ,
      ENNReal.ofReal ((passageTime ω x z : ℝ) + passageTime ω z (ρ (P₁.length + k)) -
        passageTime ω x (ρ (P₁.length + k))) :=
    iSup_congr fun ρ => iSup_congr fun hρ =>
      excessMeas_ofReal_rayExcess_eq_iInf hρ.1 z P₁.length
  rw [h1, iSup_iInf_eq_iInf_iSup_of_compact (excessMeas_isCompact_cyl ω x P₁)]
  · exact iInf_congr fun k => excessMeas_iSup_paths_eq ω x P₁ z k
  · intro k ρ hρ
    refine ENNReal.ofReal_le_ofReal ?_
    exact antitone_excessSeq hρ.1 z (by omega)
  · intro k r
    have hcont : Continuous fun ρ : ℕ → ℤ × ℤ => ENNReal.ofReal ((passageTime ω x z : ℝ) +
        passageTime ω z (ρ (P₁.length + k)) - passageTime ω x (ρ (P₁.length + k))) :=
      (continuous_of_discreteTopology (f := fun v : ℤ × ℤ => ENNReal.ofReal ((passageTime ω x z : ℝ) +
        passageTime ω z v - passageTime ω x v))).comp (continuous_apply (P₁.length + k))
    exact isClosed_le continuous_const hcont

/-! ### Measurability (S3a) -/

/-- The measurable family of the right side of S2b: for a fixed path `Q`, the term at its end is Borel, and the
index condition is a Borel set of configurations. -/
private theorem excessMeas_measurable_term (x z : ℤ × ℤ) (P₁ Q : List (ℤ × ℤ)) (k : ℕ) :
    Measurable fun ω : Config =>
      ⨆ (_ : Q.length = P₁.length + k ∧ P₁ <+: Q ∧ (cyl ω x Q).Nonempty),
        ENNReal.ofReal ((passageTime ω x z : ℝ) +
          passageTime ω z ((x :: Q).getLast (List.cons_ne_nil _ _)) -
          passageTime ω x ((x :: Q).getLast (List.cons_ne_nil _ _))) := by
  classical
  have hset : MeasurableSet {ω : Config |
      Q.length = P₁.length + k ∧ P₁ <+: Q ∧ (cyl ω x Q).Nonempty} := by
    by_cases hQ : Q.length = P₁.length + k ∧ P₁ <+: Q
    · have : {ω : Config | Q.length = P₁.length + k ∧ P₁ <+: Q ∧ (cyl ω x Q).Nonempty} =
          {ω : Config | (cyl ω x Q).Nonempty} := by
        ext ω
        simp [hQ.1, hQ.2]
      rw [this]
      exact measurableSet_cyl_nonempty x Q
    · have : {ω : Config | Q.length = P₁.length + k ∧ P₁ <+: Q ∧ (cyl ω x Q).Nonempty} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -⟩
        exact hQ ⟨h1, h2⟩
      rw [this]
      exact MeasurableSet.empty
  have hval : Measurable fun ω : Config => ENNReal.ofReal ((passageTime ω x z : ℝ) +
      passageTime ω z ((x :: Q).getLast (List.cons_ne_nil _ _)) -
      passageTime ω x ((x :: Q).getLast (List.cons_ne_nil _ _))) :=
    (((Shape.measurable_passageTime_real x z).add
      (Shape.measurable_passageTime_real z _)).sub (Shape.measurable_passageTime_real x _)).ennreal_ofReal
  simp_rw [iSup_eq_if]
  exact Measurable.ite hset hval measurable_const

/-- **S3a.** The supremum over the rays of a cylinder of the (`ℝ≥0∞`-valued) excess of `z` is Borel in the
configuration. -/
theorem measurable_iSup_cyl_ofReal_rayExcess (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) (z : ℤ × ℤ) :
    Measurable fun ω : Config => ⨆ ρ ∈ cyl ω x P₁, ENNReal.ofReal (rayExcess ω x z ρ) := by
  simp_rw [iSup_cyl_ofReal_rayExcess_eq_iInf_iSup]
  exact Measurable.iInf fun k => Measurable.iSup fun Q => excessMeas_measurable_term x z P₁ Q k

/-! ### The `EReal`-valued supremum -/

/-- The coercion `ℝ≥0∞ → EReal` commutes with the supremum over a nonempty set. -/
private theorem excessMeas_coe_iSup_mem {α : Type*} (C : Set α) (hC : C.Nonempty) (a : α → ℝ≥0∞) :
    (((⨆ ρ ∈ C, a ρ : ℝ≥0∞)) : EReal) = ⨆ ρ ∈ C, (a ρ : EReal) := by
  have : Nonempty C := hC.to_subtype
  rw [← iSup_subtype'', ← iSup_subtype'']
  exact Monotone.map_ciSup_of_continuousAt (f := ((↑) : ℝ≥0∞ → EReal))
    continuous_coe_ennreal_ereal.continuousAt
    (fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.2 h) (OrderTop.bddAbove _)

open scoped Classical in
/-- Pointwise form of the `EReal` supremum: the coercion of the `ℝ≥0∞` supremum on a nonempty cylinder, and `⊥`
on an empty one. -/
private theorem excessMeas_iSup_cyl_ereal (ω : Config) (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) (z : ℤ × ℤ) :
    (⨆ (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁), ((rayExcess ω x z ρ : ℝ) : EReal)) =
      if (cyl ω x P₁).Nonempty then
        ((⨆ ρ ∈ cyl ω x P₁, ENNReal.ofReal (rayExcess ω x z ρ) : ℝ≥0∞) : EReal) else ⊥ := by
  split_ifs with hne
  · rw [excessMeas_coe_iSup_mem _ hne]
    refine iSup_congr fun ρ => iSup_congr fun hρ => ?_
    rw [EReal.coe_ennreal_ofReal, max_eq_left (rayExcess_nonneg (z := z) hρ.1)]
  · rw [not_nonempty_iff_eq_empty.1 hne]
    simp

/-- **S3a (`EReal` form).** The supremum over the rays of a cylinder of the excess of `z`, in `EReal`, is Borel in
the configuration. -/
theorem measurable_iSup_cyl_rayExcess (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) (z : ℤ × ℤ) :
    Measurable fun ω : Config =>
      ⨆ (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁), ((rayExcess ω x z ρ : ℝ) : EReal) := by
  classical
  have hfun : (fun ω : Config =>
      ⨆ (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁), ((rayExcess ω x z ρ : ℝ) : EReal)) = fun ω : Config =>
      if (cyl ω x P₁).Nonempty then
        ((⨆ ρ ∈ cyl ω x P₁, ENNReal.ofReal (rayExcess ω x z ρ) : ℝ≥0∞) : EReal) else ⊥ :=
    funext fun ω => excessMeas_iSup_cyl_ereal ω x P₁ z
  rw [hfun]
  exact Measurable.ite (measurableSet_cyl_nonempty x P₁)
    (measurable_coe_ennreal_ereal.comp (measurable_iSup_cyl_ofReal_rayExcess x P₁ z))
    measurable_const

/-! ### Measurability along a Borel family of vertices (S3b) -/

/-- **S3b.** The supremum over `m` and over the rays of a cylinder of the excess of the vertex `G ω x m` is Borel
in the configuration, for a Borel family of rays `G`. -/
theorem measurable_iSup_iSup_cyl_rayExcess {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : Measurable G)
    (x : ℤ × ℤ) (P₁ : List (ℤ × ℤ)) :
    Measurable fun ω : Config =>
      ⨆ (m : ℕ) (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl ω x P₁), ((rayExcess ω x (G ω x m) ρ : ℝ) : EReal) := by
  refine Measurable.iSup fun m => ?_
  have hΦ : Measurable fun p : Config × (ℤ × ℤ) =>
      ⨆ (ρ : ℕ → ℤ × ℤ) (_ : ρ ∈ cyl p.1 x P₁), ((rayExcess p.1 x p.2 ρ : ℝ) : EReal) :=
    measurable_from_prod_countable_left fun z => measurable_iSup_cyl_rayExcess x P₁ z
  have hGm : Measurable fun ω : Config => G ω x m :=
    (measurable_pi_apply m).comp ((measurable_pi_apply x).comp hG)
  exact (hΦ.comp (measurable_id.prodMk hGm) :)

end AhlbergHoffman.A2.PartE
