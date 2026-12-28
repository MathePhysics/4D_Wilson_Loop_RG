module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
public import CoreLean.WilsonLoop.Proof.FlatHolonomy
public import CoreLean.WilsonLoop.Proof.Observable
public import CoreLean.WilsonLoop.Proof.RefineLift
public import CoreLean.WilsonLoop.Proof.SmallLoops

/-!
# Loops of small diameter in a nearly flat field

[WL], the proof of `prop:nonvanishing`: a loop of small diameter with `P` bonds "is the image of a
closed path of `ℝ⁴`, which lies in a box of side `D ≤ P/2`", and "the box embeds in the torus
because `3 diam(C) < T`".  With `lem:flat-holonomy` the character of the holonomy of a field whose
plaquettes are within `t` of `1` is therefore within `1.06 c_π (3/2) P² t` of `1`, where
`3DPt ≤ (3/2) P² t`.

## Main statements

* `Loop.exists_latticeBox_of_smallDiameter`: a loop of small diameter consists of bonds of a box
  (`LatticeBox`) whose side is at most `diam(C)`, hence at most `P/2`.
* `Loop.liftDiam_refine`, `Loop.smallDiameter_refine_iff`: the diameter of the loop read on the
  lattice `r` times finer is `r` times that of the loop, and the loop has small diameter there if
  and only if it has.
* `Loop.norm_character_hol_sub_one_le_of_smallDiameter`: `|χ(U(C)) - 1| ≤ 1.06 c_π (3/2) (rP)² t`
  for a loop read on the lattice `r` times finer.
* `Ensemble.norm_observable_sub_one_le_of_smallDiameter`: `|W_𝒞(U) - 1|` is at most the sum of
  these bounds over the loops.

## References

* [WL] `lem:flat-holonomy`, `lem:corners`(iv), `prop:nonvanishing`, `def:loop-ensemble`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean

namespace WilsonLoop

open LatticePaths

variable {N n : ℕ} {G : GaugeGroup N}

namespace Loop

variable [NeZero n] (C : Loop n)

/-! ### The box of a loop of small diameter -/

/-- Two sites of the lift of a loop whose lift is closed differ in each coordinate by at most
`diam(C)`. -/
theorem abs_liftSite_sub_le_liftDiam (h : C.liftSite C.perimeter = C.liftSite 0) (i j : ℕ)
    (μ : Fin 4) : |(C.liftSite i μ : ℝ) - C.liftSite j μ| ≤ C.liftDiam := by
  have hd := (dist_le_pi_dist (C.point i) (C.point j) μ).trans
    (C.dist_point_le_liftDiam h (Nat.cast_nonneg i) (Nat.cast_nonneg j))
  simpa [point, Real.dist_eq] using hd

/-- **A loop of small diameter lies in a box** ([WL], the proof of `prop:nonvanishing`): its bonds
are bonds of a box whose side is at most `diam(C)`, hence at most `P(C)/2`
(`Loop.diam_le_half_of_closed`, `lem:corners`(iv)).  The box embeds in the torus, as its side is
less than the period (`LatticeBox.side_lt`). -/
theorem exists_latticeBox_of_smallDiameter (hC : C.SmallDiameter) :
    ∃ B : LatticeBox n, (B.side : ℝ) ≤ C.liftDiam ∧ ∀ b ∈ C.bonds, B.IsBond b := by
  have hD : 0 ≤ C.liftDiam := Metric.diam_nonneg
  have h3 : 3 * C.liftDiam < n := hC.2
  -- the corner of the box has the least coordinates of the lift
  have hne : (Finset.range (C.perimeter + 1)).Nonempty := ⟨0, by simp⟩
  choose i₀ _ hmin using fun μ ↦
    Finset.exists_min_image (Finset.range (C.perimeter + 1)) (C.liftSite · μ) hne
  refine ⟨⟨ofs 0 fun μ ↦ C.liftSite (i₀ μ) μ, ⌊C.liftDiam⌋₊, ?_⟩, Nat.floor_le hD, fun b hb ↦ ?_⟩
  · exact (Nat.floor_lt hD).2 (by linarith)
  -- the offsets of the sites of the lift from the corner
  have hcube : ∀ i ≤ C.perimeter, LatticePaths.InBox 0 (fun _ ↦ ((⌊C.liftDiam⌋₊ : ℕ) : ℤ))
      fun μ ↦ C.liftSite i μ - C.liftSite (i₀ μ) μ := fun i hi μ ↦ by
    refine ⟨sub_nonneg.2 (hmin μ i (by simpa using Nat.lt_succ_of_le hi)), ?_⟩
    have h1 := (le_abs_self _).trans (C.abs_liftSite_sub_le_liftDiam hC.1 i (i₀ μ) μ)
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.2 hD)]
    exact Int.le_floor.2 (by exact_mod_cast h1)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hmod : i % C.perimeter = i := Nat.mod_eq_of_lt hi
  refine ⟨_, hcube i hi.le, ?_, ?_⟩
  · refine Eq.subst (motive := LatticePaths.InBox 0 _) (funext fun μ ↦ ?_) (hcube (i + 1) hi)
    have ho : C.orientAt i = (C.bonds[i].dir, C.bonds[i].pos) := by
      simp [orientAt, hmod, orients, Bond.orient, List.getD_eq_getElem?_getD, hi]
    rw [C.liftSite_succ, ho]
    by_cases hμ : μ = C.bonds[i].dir <;> cases C.bonds[i].pos <;>
      simp [orientVec, hμ, add_sub_right_comm]
  · have h := C.cast_liftSite_eq_siteAt i
    have hs : C.siteAt i = C.bonds[i].site := by simp [siteAt, Nat.mod_eq_of_lt hi]
    rw [← hs, ← h]
    funext μ
    simp [ofs]

/-! ### The diameter on a finer lattice -/

variable (r : ℕ) (hr : 0 < r)

/-- The diameter of a loop read on the lattice `r` times finer is `r` times its diameter ([WL]
`eq:lengths-at-step`). -/
theorem liftDiam_refine : (C.refine r hr).liftDiam = r * C.liftDiam := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h : (C.refine r hr).point '' Set.Icc (0 : ℝ) (C.refine r hr).perimeter =
      (r : ℝ) • (C.point '' Set.Icc (0 : ℝ) C.perimeter) := by
    rw [← Set.image_smul, Set.image_image]
    ext x
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      rw [C.perimeter_refine, Nat.cast_mul] at h1
      exact ⟨t / r, ⟨by positivity, (div_le_iff₀' hrR).2 h1⟩, (C.point_refine_eq r hr h0).symm⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨r * t, ⟨by positivity, ?_⟩, C.point_refine_mul r hr h0⟩
      rw [C.perimeter_refine, Nat.cast_mul]
      gcongr
  rw [liftDiam, h, diam_smul₀, Real.norm_natCast, liftDiam]

/-- **A loop has small diameter on a finer lattice if and only if it has** ([WL]
`def:loop-ensemble`(ii)): the period and the diameter are both multiplied by `r`. -/
theorem smallDiameter_refine_iff : (C.refine r hr).SmallDiameter ↔ C.SmallDiameter := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rw [smallDiameter_iff, smallDiameter_iff, C.liftDiam_refine r hr, C.perimeter_refine r hr,
    Nat.cast_mul, mul_left_comm, mul_lt_mul_iff_right₀ hrR]
  refine and_congr_left fun _ ↦ ?_
  simp only [funext_iff, C.liftSite_refine_mul r hr, C.liftSite_refine_zero r hr]
  exact forall_congr' fun μ ↦ mul_right_inj' (Nat.cast_ne_zero.2 hr.ne')

/-! ### The holonomy in a nearly flat field -/

/-- **The holonomy of a loop of small diameter in a nearly flat field** ([WL] `lem:flat-holonomy`,
as in the proof of `prop:nonvanishing`).  Let `C` be a loop of small diameter with `P` bonds, read
on the lattice `r` times finer, on which it has `rP` bonds, and `U` a gauge field of that lattice
with values in `G` whose plaquettes are within `t` of `1`, with `(3/2) (rP)² t ≤ min (1/10, r_G)`.
Then `|χ(U(C)) - 1| ≤ 1.06 c_π (3/2) (rP)² t` for every irreducible unitary representation `π` with
the character `χ`.

[WL] has the condition with `log (1 + r_G) ≤ r_G` in the place of `r_G`. -/
theorem norm_character_hol_sub_one_le_of_smallDiameter {r : ℕ} (hr : 0 < r) {rG : ℝ}
    (hG : G.IsLogRadius rG) (hC : C.SmallDiameter) {U : GField G (r * n)} {t : ℝ}
    (hU : PlaqBound U.toConfig Set.univ t)
    (hs : 3 / 2 * (r * C.perimeter : ℝ) ^ 2 * t ≤ min (1 / 10) rG) (π : Irrep G) :
    ‖π.character (C.hol r U) - 1‖ ≤
      1.06 * π.repConst * (3 / 2 * (r * C.perimeter : ℝ) ^ 2 * t) := by
  have : NeZero (r * n) := ⟨(Nat.mul_pos hr (NeZero.pos n)).ne'⟩
  have hC' := (C.smallDiameter_refine_iff r hr).2 hC
  obtain ⟨B, hside, hB⟩ := (C.refine r hr).exists_latticeBox_of_smallDiameter hC'
  have hD := hside.trans ((C.refine r hr).diam_le_half_of_closed hC'.1)
  rw [C.perimeter_refine r hr, Nat.cast_mul] at hD
  have hU' : PlaqBound U.toConfig B.sites t := plaqBound_mono (Set.subset_univ _) hU
  obtain ⟨b, hb⟩ := List.exists_mem_of_length_pos (C.refine r hr).perimeter_pos
  have ht := B.nonneg_of_plaqBound hU' (B.one_le_side_of_isBond (hB b hb))
  have hlen : ((refinePath r C.bonds).length : ℝ) = r * C.perimeter := by
    rw [length_refinePath, Nat.cast_mul, perimeter]
  have hle : 3 * B.side * (refinePath r C.bonds).length * t ≤
      3 / 2 * (r * C.perimeter : ℝ) ^ 2 * t := by
    rw [hlen]
    have h : (B.side : ℝ) * (r * C.perimeter) ≤ r * C.perimeter / 2 * (r * C.perimeter) := by
      gcongr
    refine mul_le_mul_of_nonneg_right ?_ ht
    linear_combination 3 * h
  have hπ := π.repConst_nonneg
  exact (B.norm_character_hol_sub_one_le hG hU' (C.isPathFromTo_refinePath r) hB
    (hle.trans hs) π).trans (by gcongr)

end Loop

/-- **The observable of an ensemble of loops of small diameter in a nearly flat field** ([WL], the
proof of `prop:nonvanishing`: "telescoping gives `|∏ᵢ f^{(i)} - 1| ≤ ∑ᵢ y(Cᵢ)`"), for the loops read
on the lattice `r` times finer and plaquettes within `t` of `1`:
`|W_𝒞(U) - 1| ≤ ∑ᵢ 1.06 c_{πᵢ} (3/2) (r P(Cᵢ))² t`, if `(3/2) (r P(Cᵢ))² t ≤ min (1/10, r_G)` for
every loop. -/
theorem Ensemble.norm_observable_sub_one_le_of_smallDiameter [NeZero n] {r : ℕ} (hr : 0 < r)
    {rG : ℝ} (hG : G.IsLogRadius rG) (E : Ensemble n G) (hE : E.SmallDiameter)
    {U : GField G (r * n)} {t : ℝ} (hU : PlaqBound U.toConfig Set.univ t)
    (hs : ∀ p ∈ E.loops, 3 / 2 * (r * p.1.perimeter : ℝ) ^ 2 * t ≤ min (1 / 10) rG) :
    ‖E.observable r U - 1‖ ≤ (E.loops.map fun p ↦
      1.06 * p.2.repConst * (3 / 2 * (r * p.1.perimeter : ℝ) ^ 2 * t)).sum := by
  have h := List.norm_prod_map_sub_prod_map_le E.loops (g := fun _ ↦ (1 : ℂ))
    (fun p _ ↦ p.2.norm_character_le_one (p.1.hol r U)) (by simp)
  rw [List.map_const', List.prod_replicate, one_pow] at h
  exact h.trans (List.sum_le_sum fun p hp ↦
    p.1.norm_character_hol_sub_one_le_of_smallDiameter hr hG (hE p hp) hU (hs p hp) p.2)

end WilsonLoop

end CoreLean
