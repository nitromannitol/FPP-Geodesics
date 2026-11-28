/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Planar.Lattice
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The boundary of a square and the angles of lattice points

* `latticeAngle z`: the angle of a lattice point seen from the origin;
* `sbtw_coe_angle`: reals `x < y < z < x + 2π` are in counterclockwise order as angles;
* `sqPt r`: the boundary of the square `[-r, r]²`, traversed clockwise with period `8 r`: it is a
  closed lattice walk (`sqPt_adj`), injective on windows shorter than a period (`sqPt_inj`), it
  covers the boundary (`exists_sqPt_eq`), and its angles turn clockwise exactly once per period
  (`sbtw_latticeAngle_sqPt`);
* `ccwSBtw_sqPt_inward`: a neighbour of the boundary inside the open square lies to the right of
  the clockwise traversal.

The angle along the boundary is lifted to a real function `sqAng r`, given on each side by an
arctangent, which decreases by `2π` over each period.
-/

@[expose] public section

open Real

namespace AhlbergHoffman.Planar

/-! ### Angles -/

/-- The angle of a lattice point, seen from the origin (`0` for the origin itself). -/
noncomputable def latticeAngle (z : ℤ × ℤ) : Real.Angle :=
  ((Complex.arg ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℝ) : Real.Angle)

/-- Reals `x < y < z < x + 2π` are in counterclockwise order as angles. -/
theorem sbtw_coe_angle {x y z : ℝ} (h₁ : x < y) (h₂ : y < z) (h₃ : z < x + 2 * π) :
    sbtw (x : Real.Angle) y z := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  rw [sbtw_iff_btw_not_btw]
  constructor
  · refine (QuotientAddGroup.btw_coe_iff' (hp' := ⟨hp⟩)).2 ?_
    rw [(toIcoMod_eq_self hp).2 ⟨by linarith, by linarith⟩,
      (toIocMod_eq_self hp).2 ⟨by linarith, by linarith⟩]
    linarith
  · intro h
    have h' := (QuotientAddGroup.btw_coe_iff' (hp' := ⟨hp⟩)).1 h
    rw [← toIcoMod_add_right, ← toIocMod_add_right,
      (toIcoMod_eq_self hp).2 ⟨by linarith, by linarith⟩,
      (toIocMod_eq_self hp).2 ⟨by linarith, by linarith⟩] at h'
    linarith

theorem complex_mk_ne_zero {z : ℤ × ℤ} (hz : z ≠ 0) : (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.zero_re, Complex.zero_im, Int.cast_eq_zero] at h1 h2
  exact hz (Prod.ext h1 h2)

theorem latticeAngle_rot90 {z : ℤ × ℤ} (hz : z ≠ 0) :
    latticeAngle (rot90 z) = latticeAngle z + ((π / 2 : ℝ) : Real.Angle) := by
  have e : (⟨((rot90 z).1 : ℝ), ((rot90 z).2 : ℝ)⟩ : ℂ) =
      Complex.I * ⟨(z.1 : ℝ), (z.2 : ℝ)⟩ := by
    apply Complex.ext <;> simp [rot90]
  unfold latticeAngle
  rw [e, Complex.arg_mul_coe_angle Complex.I_ne_zero (complex_mk_ne_zero hz), Complex.arg_I,
    add_comm]

/-- On the east side of a square the angle is an arctangent. -/
theorem latticeAngle_east {r : ℤ} (hr : 0 < r) (t : ℤ) :
    latticeAngle (r, t) = ((arctan ((t : ℝ) / r) : ℝ) : Real.Angle) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : 0 < √(1 + ((t : ℝ) / r) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs' := hs.ne'
  have hz : (⟨(r : ℝ), (t : ℝ)⟩ : ℂ) = ((r * √(1 + ((t : ℝ) / r) ^ 2) : ℝ) : ℂ) *
      (Real.Angle.cos (arctan ((t : ℝ) / r) : ℝ) +
        Real.Angle.sin (arctan ((t : ℝ) / r) : ℝ) * Complex.I) := by
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_arctan, Real.sin_arctan]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.I_re, Complex.I_im, Complex.mul_im, mul_zero, zero_mul, sub_zero,
        add_zero, zero_add, mul_one, sub_self] <;>
      generalize √(1 + ((t : ℝ) / r) ^ 2) = S at hs' ⊢ <;>
      field_simp
  unfold latticeAngle
  dsimp only
  rw [hz, Complex.arg_mul_cos_add_sin_mul_I_coe_angle (by positivity)]

theorem latticeAngle_north {r : ℤ} (hr : 0 < r) (t : ℤ) :
    latticeAngle (-t, r) = ((arctan ((t : ℝ) / r) - 3 * π / 2 : ℝ) : Real.Angle) := by
  have hz : ((r, t) : ℤ × ℤ) ≠ 0 := fun h => by
    have := congrArg Prod.fst h; simp at this; omega
  have e : ((-t, r) : ℤ × ℤ) = rot90 (r, t) := rfl
  rw [e, latticeAngle_rot90 hz, latticeAngle_east hr, ← Real.Angle.coe_add,
    Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨1, by push_cast; ring⟩

theorem latticeAngle_west {r : ℤ} (hr : 0 < r) (t : ℤ) :
    latticeAngle (-r, -t) = ((arctan ((t : ℝ) / r) - π : ℝ) : Real.Angle) := by
  have hz : ((r, t) : ℤ × ℤ) ≠ 0 := fun h => by
    have := congrArg Prod.fst h; simp at this; omega
  have hz' : rot90 ((r, t) : ℤ × ℤ) ≠ 0 := fun h => by
    have := congrArg Prod.snd h; simp [rot90] at this; omega
  have e : ((-r, -t) : ℤ × ℤ) = rot90 (rot90 (r, t)) := rfl
  rw [e, latticeAngle_rot90 hz', latticeAngle_rot90 hz, latticeAngle_east hr,
    ← Real.Angle.coe_add, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨1, by push_cast; ring⟩

theorem latticeAngle_south {r : ℤ} (hr : 0 < r) (t : ℤ) :
    latticeAngle (t, -r) = ((arctan ((t : ℝ) / r) - π / 2 : ℝ) : Real.Angle) := by
  have hz : ((r, t) : ℤ × ℤ) ≠ 0 := fun h => by
    have := congrArg Prod.fst h; simp at this; omega
  have hz' : rot90 ((r, t) : ℤ × ℤ) ≠ 0 := fun h => by
    have := congrArg Prod.snd h; simp [rot90] at this; omega
  have hz'' : rot90 (rot90 ((r, t) : ℤ × ℤ)) ≠ 0 := fun h => by
    have := congrArg Prod.fst h; simp [rot90] at this; omega
  have e : ((t, -r) : ℤ × ℤ) = rot90 (rot90 (rot90 (r, t))) := by simp [rot90]
  rw [e, latticeAngle_rot90 hz'', latticeAngle_rot90 hz', latticeAngle_rot90 hz,
    latticeAngle_east hr, ← Real.Angle.coe_add, ← Real.Angle.coe_add, ← Real.Angle.coe_add,
    Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨1, by push_cast; ring⟩

/-! ### The boundary of a square -/

/-- The open square `(-r, r)²`. -/
def InBox (r : ℤ) (z : ℤ × ℤ) : Prop := -r < z.1 ∧ z.1 < r ∧ -r < z.2 ∧ z.2 < r

/-- The closed square `[-r, r]²`. -/
def InClosedBox (r : ℤ) (z : ℤ × ℤ) : Prop := -r ≤ z.1 ∧ z.1 ≤ r ∧ -r ≤ z.2 ∧ z.2 ≤ r

/-- The boundary of the square `[-r, r]²` from the corner `(r, r)`, clockwise: down the east
side, west along the south side, up the west side and east along the north side. It is used for
`0 ≤ m ≤ 8 r`, and the theorems assume `0 < r`. -/
def sqPt0 (r m : ℤ) : ℤ × ℤ :=
  if m ≤ 2 * r then (r, r - m)
  else if m ≤ 4 * r then (3 * r - m, -r)
  else if m ≤ 6 * r then (-r, m - 5 * r)
  else (m - 7 * r, r)

theorem sqPt0_east {r m : ℤ} (h : m ≤ 2 * r) : sqPt0 r m = (r, r - m) := by
  simp [sqPt0, h]

theorem sqPt0_south {r m : ℤ} (h₁ : 2 * r ≤ m) (h₂ : m ≤ 4 * r) :
    sqPt0 r m = (3 * r - m, -r) := by
  unfold sqPt0
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq]; omega)

theorem sqPt0_west {r m : ℤ} (hr : 0 < r) (h₁ : 4 * r ≤ m) (h₂ : m ≤ 6 * r) :
    sqPt0 r m = (-r, m - 5 * r) := by
  unfold sqPt0
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq]; omega)

theorem sqPt0_north {r m : ℤ} (hr : 0 < r) (h₁ : 6 * r ≤ m) : sqPt0 r m = (m - 7 * r, r) := by
  unfold sqPt0
  split_ifs <;> first | rfl | omega | (simp only [Prod.mk.injEq]; omega)

theorem sqPt0_adj {r m : ℤ} (h₁ : m < 8 * r) :
    squareLattice.Adj (sqPt0 r m) (sqPt0 r (m + 1)) := by
  rw [squareLattice_adj_iff]
  unfold sqPt0
  split_ifs <;> dsimp only <;> omega

theorem sqPt0_inj {r m m' : ℤ} (hr : 0 < r) (h₁ : m < 8 * r) (h₁' : m' < 8 * r)
    (h : sqPt0 r m = sqPt0 r m') : m = m' := by
  unfold sqPt0 at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem sqPt0_eight {r : ℤ} (hr : 0 < r) : sqPt0 r (8 * r) = sqPt0 r 0 := by
  rw [sqPt0_north hr (by omega), sqPt0_east (by omega)]
  simp only [Prod.mk.injEq]
  omega

theorem sqPt0_mem {r m : ℤ} (hr : 0 < r) (h₀ : 0 ≤ m) (h₁ : m ≤ 8 * r) :
    InClosedBox r (sqPt0 r m) ∧ ¬ InBox r (sqPt0 r m) := by
  unfold InClosedBox InBox sqPt0
  split_ifs <;> dsimp only <;> omega

theorem exists_sqPt0_eq {r : ℤ} (hr : 0 < r) {z : ℤ × ℤ} (hz : InClosedBox r z)
    (hz' : ¬ InBox r z) : ∃ m, 0 ≤ m ∧ m < 8 * r ∧ sqPt0 r m = z := by
  unfold InClosedBox at hz
  unfold InBox at hz'
  by_cases h1 : z.1 = r
  · refine ⟨r - z.2, by omega, by omega, ?_⟩
    rw [sqPt0_east (by omega)]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  by_cases h2 : z.2 = -r
  · refine ⟨3 * r - z.1, by omega, by omega, ?_⟩
    rw [sqPt0_south (by omega) (by omega)]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  by_cases h3 : z.1 = -r
  · refine ⟨z.2 + 5 * r, by omega, by omega, ?_⟩
    rw [sqPt0_west hr (by omega) (by omega)]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · refine ⟨z.1 + 7 * r, by omega, by omega, ?_⟩
    rw [sqPt0_north hr (by omega)]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-- The boundary of the square `[-r, r]²`, traversed clockwise from the corner `(r, r)` with
period `8 r`. The theorems assume `0 < r`. -/
def sqPt (r s : ℤ) : ℤ × ℤ := sqPt0 r (s % (8 * r))

theorem emod_bounds {r : ℤ} (hr : 0 < r) (s : ℤ) : 0 ≤ s % (8 * r) ∧ s % (8 * r) < 8 * r :=
  ⟨Int.emod_nonneg s (by omega), Int.emod_lt_of_pos s (by omega)⟩

theorem emod_add_one {n : ℤ} (hn : 1 < n) (s : ℤ) :
    (s + 1) % n = s % n + 1 ∨ (s % n = n - 1 ∧ (s + 1) % n = 0) := by
  have h0 := Int.emod_nonneg s (show n ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos s (show 0 < n by omega)
  rw [Int.add_emod, Int.emod_eq_of_lt (show (0 : ℤ) ≤ 1 by omega) hn]
  by_cases h : s % n + 1 < n
  · left; exact Int.emod_eq_of_lt (by omega) h
  · right
    refine ⟨by omega, ?_⟩
    rw [show s % n + 1 = n by omega, Int.emod_self]

theorem sqPt_eq_sqPt0 {r m : ℤ} (h₀ : 0 ≤ m) (h₁ : m < 8 * r) : sqPt r m = sqPt0 r m := by
  rw [sqPt, Int.emod_eq_of_lt h₀ h₁]

theorem sqPt_add_period (r s : ℤ) : sqPt r (s + 8 * r) = sqPt r s := by
  rw [sqPt, sqPt, Int.add_emod_right]

theorem sqPt_succ {r : ℤ} (hr : 0 < r) (s : ℤ) : sqPt r (s + 1) = sqPt0 r (s % (8 * r) + 1) := by
  rcases emod_add_one (show 1 < 8 * r by omega) s with h | ⟨h, h'⟩
  · rw [sqPt, h]
  · rw [sqPt, h', h, show 8 * r - 1 + 1 = 8 * r by ring, sqPt0_eight hr]

theorem sqPt_pred {r : ℤ} (hr : 0 < r) {s : ℤ} (hs : 0 < s % (8 * r)) :
    sqPt r (s - 1) = sqPt0 r (s % (8 * r) - 1) := by
  rcases emod_add_one (show 1 < 8 * r by omega) (s - 1) with h | ⟨h, h'⟩
  · rw [sub_add_cancel] at h
    rw [sqPt, h, add_sub_cancel_right]
  · rw [sub_add_cancel] at h'
    omega

theorem sqPt_adj {r : ℤ} (hr : 0 < r) (s : ℤ) : squareLattice.Adj (sqPt r s) (sqPt r (s + 1)) := by
  rw [sqPt_succ hr, sqPt]
  exact sqPt0_adj (emod_bounds hr s).2

theorem sqPt_mem {r : ℤ} (hr : 0 < r) (s : ℤ) :
    InClosedBox r (sqPt r s) ∧ ¬ InBox r (sqPt r s) :=
  sqPt0_mem hr (emod_bounds hr s).1 (emod_bounds hr s).2.le

/-- The boundary walk is injective on windows shorter than a period. -/
theorem sqPt_inj {r s s' : ℤ} (hr : 0 < r) (h₁ : s ≤ s') (h₂ : s' < s + 8 * r)
    (h : sqPt r s = sqPt r s') : s = s' := by
  have hm := sqPt0_inj hr (emod_bounds hr s).2 (emod_bounds hr s').2 h
  have e := Int.emod_add_mul_ediv s (8 * r)
  have e' := Int.emod_add_mul_ediv s' (8 * r)
  obtain ⟨q, hq⟩ : ∃ q, s / (8 * r) = q := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', s' / (8 * r) = q' := ⟨_, rfl⟩
  rw [hq] at e
  rw [hq'] at e'
  rcases lt_trichotomy q q' with hlt | rfl | hlt
  · have : 8 * r * (q + 1) ≤ 8 * r * q' := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  · omega
  · have : 8 * r * (q' + 1) ≤ 8 * r * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith

/-- Every boundary point of the square is reached within one period after any position. -/
theorem exists_sqPt_eq {r : ℤ} (hr : 0 < r) (s₀ : ℤ) {z : ℤ × ℤ} (hz : InClosedBox r z)
    (hz' : ¬ InBox r z) : ∃ L, 0 ≤ L ∧ L < 8 * r ∧ sqPt r (s₀ + L) = z := by
  obtain ⟨m, hm₀, hm₁, rfl⟩ := exists_sqPt0_eq hr hz hz'
  refine ⟨(m - s₀) % (8 * r), (emod_bounds hr _).1, (emod_bounds hr _).2, ?_⟩
  rw [sqPt, Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt hm₀ hm₁]

/-! ### The angle along the boundary -/

/-- A real lift of the angle along `sqPt0 r`, for `0 ≤ m ≤ 8 r`. -/
noncomputable def sqAng0 (r m : ℤ) : ℝ :=
  if m ≤ 2 * r then arctan (((r - m : ℤ) : ℝ) / r)
  else if m ≤ 4 * r then arctan (((3 * r - m : ℤ) : ℝ) / r) - π / 2
  else if m ≤ 6 * r then arctan (((5 * r - m : ℤ) : ℝ) / r) - π
  else arctan (((7 * r - m : ℤ) : ℝ) / r) - 3 * π / 2

theorem latticeAngle_sqPt0 {r : ℤ} (hr : 0 < r) (m : ℤ) :
    latticeAngle (sqPt0 r m) = (sqAng0 r m : Real.Angle) := by
  unfold sqPt0 sqAng0
  split_ifs
  · exact latticeAngle_east hr _
  · exact latticeAngle_south hr _
  · rw [show ((-r, m - 5 * r) : ℤ × ℤ) = (-r, -(5 * r - m)) by
      simp only [Prod.mk.injEq, true_and]; ring]
    exact latticeAngle_west hr _
  · rw [show ((m - 7 * r, r) : ℤ × ℤ) = (-(7 * r - m), r) by
      simp only [Prod.mk.injEq, and_true]; ring]
    exact latticeAngle_north hr _

theorem sqAng0_succ_lt {r m : ℤ} (hr : 0 < r) (h₀ : 0 ≤ m) (h₁ : m < 8 * r) :
    sqAng0 r (m + 1) < sqAng0 r m := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have step : ∀ x : ℤ, arctan (((x - (m + 1) : ℤ) : ℝ) / r) < arctan (((x - m : ℤ) : ℝ) / r) := by
    intro x
    apply arctan_strictMono
    apply div_lt_div_of_pos_right _ hr'
    exact_mod_cast (by omega : x - (m + 1) < x - m)
  have jlt : arctan (((r - 1 : ℤ) : ℝ) / r) < π / 4 := by
    rw [← arctan_one]
    apply arctan_strictMono
    rw [div_lt_one hr']
    exact_mod_cast (by omega : r - 1 < r)
  have jm : arctan (((-r : ℤ) : ℝ) / r) = -(π / 4) := by
    rw [Int.cast_neg, neg_div, div_self hr'.ne', arctan_neg, arctan_one]
  unfold sqAng0
  split_ifs <;>
    first
    | omega
    | linarith [step r, step (3 * r), step (5 * r), step (7 * r)]
    | (obtain rfl : m = 2 * r := by omega
       rw [show 3 * r - (2 * r + 1) = r - 1 by ring, show r - 2 * r = -r by ring]
       linarith)
    | (obtain rfl : m = 4 * r := by omega
       rw [show 5 * r - (4 * r + 1) = r - 1 by ring, show 3 * r - 4 * r = -r by ring]
       linarith)
    | (obtain rfl : m = 6 * r := by omega
       rw [show 7 * r - (6 * r + 1) = r - 1 by ring, show 5 * r - 6 * r = -r by ring]
       linarith)

theorem sqAng0_eight {r : ℤ} (hr : 0 < r) : sqAng0 r (8 * r) = sqAng0 r 0 - 2 * π := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold sqAng0
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), show 7 * r - 8 * r = -r by ring, show r - 0 = r by ring,
    Int.cast_neg, neg_div, div_self hr'.ne', arctan_neg, arctan_one]
  ring

/-- A real lift of the angle along `sqPt r`. -/
noncomputable def sqAng (r s : ℤ) : ℝ := sqAng0 r (s % (8 * r)) - 2 * π * (s / (8 * r) : ℤ)

theorem latticeAngle_sqPt {r : ℤ} (hr : 0 < r) (s : ℤ) :
    latticeAngle (sqPt r s) = (sqAng r s : Real.Angle) := by
  rw [sqPt, latticeAngle_sqPt0 hr, sqAng, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨s / (8 * r), by ring⟩

theorem sqAng_succ_lt {r : ℤ} (hr : 0 < r) (s : ℤ) : sqAng r (s + 1) < sqAng r s := by
  have e := Int.emod_add_mul_ediv s (8 * r)
  have e' := Int.emod_add_mul_ediv (s + 1) (8 * r)
  have b := emod_bounds hr s
  have b' := emod_bounds hr (s + 1)
  unfold sqAng
  obtain ⟨q, hq⟩ : ∃ q, s / (8 * r) = q := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', (s + 1) / (8 * r) = q' := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, s % (8 * r) = m := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', (s + 1) % (8 * r) = m' := ⟨_, rfl⟩
  rw [hq, hm] at e
  rw [hq', hm'] at e'
  rw [hm] at b
  rw [hm'] at b'
  rw [hq, hq', hm, hm']
  rcases lt_trichotomy q' q with hlt | rfl | hlt
  · have : 8 * r * (q' + 1) ≤ 8 * r * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  · obtain rfl : m' = m + 1 := by omega
    linarith [sqAng0_succ_lt hr b.1 b.2]
  · obtain rfl : q' = q + 1 := by
      by_contra hne
      have : 8 * r * (q + 2) ≤ 8 * r * q' := mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith
    obtain rfl : m' = 0 := by nlinarith
    obtain rfl : m = 8 * r - 1 := by nlinarith
    have h1 := sqAng0_succ_lt hr (m := 8 * r - 1) (by omega) (by omega)
    rw [show 8 * r - 1 + 1 = 8 * r by ring, sqAng0_eight hr] at h1
    push_cast
    linarith

theorem sqAng_add_period {r : ℤ} (hr : 0 < r) (s : ℤ) : sqAng r (s + 8 * r) = sqAng r s - 2 * π := by
  unfold sqAng
  rw [Int.add_emod_right, show s + 8 * r = s + 1 * (8 * r) by ring,
    Int.add_mul_ediv_right _ _ (show 8 * r ≠ 0 by omega)]
  push_cast
  ring

/-- Along the clockwise boundary the angles turn clockwise: positions `s < s₁ < s₂` within one
period have angles in counterclockwise order `s₂, s₁, s`. -/
theorem sbtw_latticeAngle_sqPt {r : ℤ} (hr : 0 < r) {s s₁ s₂ : ℤ} (h₁ : s < s₁) (h₂ : s₁ < s₂)
    (h₃ : s₂ < s + 8 * r) :
    sbtw (latticeAngle (sqPt r s₂)) (latticeAngle (sqPt r s₁)) (latticeAngle (sqPt r s)) := by
  have hA := strictAnti_int_of_succ_lt (sqAng_succ_lt hr)
  rw [latticeAngle_sqPt hr, latticeAngle_sqPt hr, latticeAngle_sqPt hr]
  have := hA h₃
  rw [sqAng_add_period hr] at this
  exact sbtw_coe_angle (hA h₂) (hA h₁) (by linarith)

/-! ### The inward side -/

theorem ccwSBtw_of_eq {u v w : ℤ × ℤ} {i j k : Fin 4} (hu : u = unitVec i) (hv : v = unitVec j)
    (hw : w = unitVec k) (h : sbtw i j k) : CcwSBtw u v w := by
  rw [hu, hv, hw]
  simpa only [CcwSBtw, dirIndex_unitVec] using h

theorem ccwSBtw_sqPt0_inward {r m : ℤ} (hr : 0 < r) (h₁ : m < 8 * r) {y : ℤ × ℤ}
    (hy : squareLattice.Adj (sqPt0 r m) y) (hin : InBox r y) :
    CcwSBtw (sqPt0 r (m - 1) - sqPt0 r m) (y - sqPt0 r m) (sqPt0 r (m + 1) - sqPt0 r m) := by
  unfold InBox at hin
  rw [squareLattice_adj_iff] at hy
  rcases lt_trichotomy m (2 * r) with ha | ha | ha
  · rw [sqPt0_east (by omega), sqPt0_east (by omega), sqPt0_east (by omega)] at *
    dsimp only at hy
    refine ccwSBtw_of_eq (i := 1) (j := 2) (k := 3) ?_ ?_ ?_ (by decide) <;>
      ext <;> simp [unitVec] <;> omega
  · rw [sqPt0_east (by omega)] at hy
    dsimp only at hy
    omega
  rcases lt_trichotomy m (4 * r) with hb | hb | hb
  · rw [sqPt0_south (by omega) (by omega), sqPt0_south (by omega) (by omega),
      sqPt0_south (by omega) (by omega)] at *
    dsimp only at hy
    refine ccwSBtw_of_eq (i := 0) (j := 1) (k := 2) ?_ ?_ ?_ (by decide) <;>
      ext <;> simp [unitVec] <;> omega
  · rw [sqPt0_south (by omega) (by omega)] at hy
    dsimp only at hy
    omega
  rcases lt_trichotomy m (6 * r) with hc | hc | hc
  · rw [sqPt0_west hr (by omega) (by omega), sqPt0_west hr (by omega) (by omega),
      sqPt0_west hr (by omega) (by omega)] at *
    dsimp only at hy
    refine ccwSBtw_of_eq (i := 3) (j := 0) (k := 1) ?_ ?_ ?_ (by decide) <;>
      ext <;> simp [unitVec] <;> omega
  · rw [sqPt0_west hr (by omega) (by omega)] at hy
    dsimp only at hy
    omega
  · rw [sqPt0_north hr (by omega), sqPt0_north hr (by omega), sqPt0_north hr (by omega)] at *
    dsimp only at hy
    refine ccwSBtw_of_eq (i := 2) (j := 3) (k := 0) ?_ ?_ ?_ (by decide) <;>
      ext <;> simp [unitVec] <;> omega

/-- A neighbour of the boundary inside the open square lies to the right of the clockwise
traversal: strictly counterclockwise from the step back to the step forward. -/
theorem ccwSBtw_sqPt_inward {r : ℤ} (hr : 0 < r) (s : ℤ) {y : ℤ × ℤ}
    (hy : squareLattice.Adj (sqPt r s) y) (hin : InBox r y) :
    CcwSBtw (sqPt r (s - 1) - sqPt r s) (y - sqPt r s) (sqPt r (s + 1) - sqPt r s) := by
  have b := emod_bounds hr s
  have hpos : 0 < s % (8 * r) := by
    by_contra h0
    rw [sqPt, show s % (8 * r) = 0 by omega, sqPt0_east (by omega), squareLattice_adj_iff] at hy
    unfold InBox at hin
    dsimp only at hy
    omega
  rw [sqPt_pred hr hpos, sqPt_succ hr]
  rw [sqPt] at hy ⊢
  exact ccwSBtw_sqPt0_inward hr b.2 hy hin

end AhlbergHoffman.Planar
