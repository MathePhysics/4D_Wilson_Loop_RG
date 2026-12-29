module

public import CoreLean.AverageSymmetry
public import CoreLean.WilsonLoop.Lattice.GFieldConfig
public import CoreLean.WilsonLoop.Proof.IteratedAverage
public import CoreLean.WilsonLoop.Proof.Refine

/-!
# The straight transports of a gauge field on a coarser lattice — [WL] `sec:coarse-loop`

For a bond `c` of a lattice whose spacing is `L` times larger, the *straight transport* `T_c(U)`
of a gauge field `U` is its transport along the straight path of the `L` fine bonds of `c`
([WL] `sec:coarse-loop`, before `lem:coarse-loop`; Core, `def:block-paths`(ii), the path `[c]`).
The straight transports form a gauge field on the coarse lattice, whose transport along a path
is the transport of `U` along the path read on the fine lattice, and whose plaquettes are the
transports of `U` around squares of side `L`.

## Main definitions

* `CoreLean.Config.straight L U`, `CoreLean.WilsonLoop.GField.straight L V`: the field
  `c ↦ T_c(U)` on the lattice with `n` sites per side, for `U` on the lattice with `L * n`.
* `CoreLean.WilsonLoop.refinePathPow L k γ`: a path of the lattice with `n` sites per side, read
  on the lattice `k` steps finer (`CoreLean.WilsonLoop.fineSize L n k` sites per side).
* `CoreLean.WilsonLoop.GField.straightPow L k V`: the straight transports of a field of the
  lattice `k` steps finer along the bonds of the lattice with `n` sites per side.

## Main statements

* `CoreLean.WilsonLoop.refineBond_eq_segZ`: a bond read on the finer lattice is upstream's signed
  straight path.
* `CoreLean.Config.hol_straight`, `CoreLean.WilsonLoop.GField.hol_straight`,
  `CoreLean.WilsonLoop.GField.hol_straightPow`: the transport of the straight field along a path
  is the transport of the fine field along the path read on the fine lattice.
* `CoreLean.Config.plaqBound_straight`, `CoreLean.WilsonLoop.GField.plaqBound_straightPow`: if
  the plaquettes of `U` are within `β` of `1`, those of the straight field of the lattice `k`
  steps coarser are within `L^{2k} β` of `1` ([WL], the proof of `lem:coarse-loop`: "an ordered
  product of conjugates of the transports around the `L^{2j}` fine plaquettes inside it").

## Implementation notes

* The straight field is the restriction to the coarse lattice opposite to the straight extension
  `CoreLean.WilsonLoop.straightExt` of `Core/CubeProblem.lean`, which extends a coarse field by
  `1` inside the blocks.
* The bound of the plaquettes is additive, `L² β` and not `(1 + β)^{L²} - 1`, by upstream's
  `CoreLean.LatticePaths.rectangle`.
* The iterates follow the recursion of `CoreLean.WilsonLoop.fineSize` and
  `CoreLean.WilsonLoop.averagePow`: the first step is the one on the finest lattice.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:coarse-loop`,
  `lem:coarse-loop`.
* Core, `def:block-paths`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths

/-! ### A bond read on the finer lattice is a straight path -/

/-- The bonds of the straight path of `k` bonds from `z` in the direction `±e_ρ`. -/
theorem LatticePaths.seg_eq_map_range [NeZero n] (ρ : Fin 4) (s : Bool) (z : Site n) :
    ∀ k : ℕ, seg ρ s z k = (List.range k).map fun j : ℕ ↦ (⟨z + j • dvec ρ s, ρ, s⟩ : Bond n)
  | 0 => rfl
  | k + 1 => by rw [seg_succ_end, seg_eq_map_range ρ s z k, List.range_succ, List.map_append,
      List.map_singleton]

namespace WilsonLoop

variable {L : ℕ}

/-- A bond read on the finer lattice is the straight path of `r` bonds of its orientation from
the image of its initial site. -/
theorem refineBond_eq_seg (r : ℕ) [NeZero (r * n)] (b : Bond n) :
    refineBond r b = seg b.dir b.pos (scaleSite r b.site) r := by
  rw [refineBond_eq_map, seg_eq_map_range]
  refine List.map_congr_left fun j _ ↦ ?_
  rw [nsmul_dvec]
  rfl

/-- A bond read on the finer lattice is upstream's signed straight path, of the signed length `r`
for a positive bond and `-r` for a negative one. -/
theorem refineBond_eq_segZ (r : ℕ) [NeZero (r * n)] (b : Bond n) :
    refineBond r b = segZ b.dir (scaleSite r b.site) (if b.pos then (r : ℤ) else -(r : ℤ)) := by
  rw [refineBond_eq_seg, segZ_eq]
  obtain ⟨x, μ, s⟩ := b
  cases s
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [seg]
    · have : sgn (-(r : ℤ)) = false := by simp [sgn]; omega
      simp [this]
  · simp [sgn]

/-- The transport along a reversed bond read on the finer lattice is the inverse of the transport
along the bond. -/
theorem _root_.CoreLean.Config.hol_refineBond_rev [NeZero n] (r : ℕ) [NeZero (r * n)]
    (U : Config N (r * n)) (b : Bond n) :
    U.hol (refineBond r b.rev) = (U.hol (refineBond r b))⁻¹ := by
  rw [refineBond_eq_segZ, refineBond_eq_segZ, Bond.rev_site, scaleSite_plus,
    ← AverageHolo.hol_segZ_neg]
  obtain ⟨x, μ, s⟩ := b
  cases s <;> simp [Bond.rev]

end WilsonLoop

/-! ### The straight transports -/

namespace Config

open WilsonLoop

variable {L : ℕ}

/-- **The straight transports** `c ↦ T_c(U)` of a configuration of the lattice with `L * n` sites
per side: the transport of `U` along the straight path of the `L` fine bonds of the bond `c` of
the lattice with `n` sites per side ([WL] `sec:coarse-loop`; Core, `def:block-paths`(ii)). -/
def straight (L : ℕ) (U : Config N (L * n)) : Config N n :=
  fun μ y ↦ U.hol (refineBond L ⟨y, μ, true⟩)

theorem straight_apply (U : Config N (L * n)) (μ : Fin 4) (y : Site n) :
    U.straight L μ y = U.hol (refineBond L ⟨y, μ, true⟩) := rfl

/-- The straight transport along a positive bond is the transport along upstream's straight path
`[c]`, the one which the average of the Core multiplies (`def:average`). -/
theorem straight_apply_eq_hol_segZ [NeZero (L * n)] (U : Config N (L * n)) (μ : Fin 4)
    (y : Site n) : U.straight L μ y = U.hol (segZ μ (scaleSite L y) (L : ℤ)) := by
  rw [straight_apply, refineBond_eq_segZ]
  rfl

/-- The straight transports of the trivial configuration are trivial. -/
@[simp]
theorem straight_one : (1 : Config N (L * n)).straight L = 1 := by
  funext μ y
  simp [straight_apply]

/-- The value of the straight field on a bond, of either orientation, is the transport along the
bond read on the fine lattice. -/
theorem val_straight [NeZero n] [NeZero (L * n)] (U : Config N (L * n)) (b : Bond n) :
    (U.straight L).val b = U.hol (refineBond L b) := by
  obtain ⟨x, μ, s⟩ := b
  cases s
  · have e : (⟨x, μ, false⟩ : Bond n) = (⟨x - unit n μ, μ, true⟩ : Bond n).rev := by
      simp [Bond.rev, Bond.plus]
    rw [e, hol_refineBond_rev]
    simp [val, Bond.rev, Bond.plus, straight_apply]
  · rfl

/-- **The transport of the straight field along a path is the transport of the fine field along
the path read on the fine lattice.** -/
theorem hol_straight [NeZero n] [NeZero (L * n)] (U : Config N (L * n)) (γ : List (Bond n)) :
    (U.straight L).hol γ = U.hol (refinePath L γ) := by
  induction γ with
  | nil => rfl
  | cons b γ ih => rw [hol_cons, refinePath_cons, hol_append, ih, val_straight]

/-- The straight transports of a gauge field are unitary. -/
theorem IsGaugeField.straight [NeZero (L * n)] {U : Config N (L * n)} (hU : U.IsGaugeField) :
    (U.straight L).IsGaugeField :=
  fun _ _ ↦ hol_isU hU _

/-- The straight transports of a configuration with values in `G` have values in `G`. -/
theorem _root_.CoreLean.LatticeKappa.IsGField.straight [NeZero (L * n)] {G : GaugeGroup N}
    {U : Config N (L * n)} (hU : LatticeKappa.IsGField G U) :
    LatticeKappa.IsGField G (U.straight L) :=
  fun _ _ ↦ hU.hol_mem _

/-- **The plaquettes of the straight field** ([WL], the proof of `lem:coarse-loop`): if the
plaquettes of a gauge field are within `β` of `1`, the plaquettes of its straight transports on
the lattice whose spacing is `L` times larger, which are its transports around squares of side
`L`, are within `L² β` of `1` (upstream's `LatticePaths.rectangle`). -/
theorem plaqBound_straight [NeZero n] [NeZero (L * n)] {U : Config N (L * n)}
    (hU : U.IsGaugeField) {β : ℝ} (hβ : 0 ≤ β) (hP : PlaqBound U Set.univ β) :
    PlaqBound (U.straight L) Set.univ ((L : ℝ) ^ 2 * β) := by
  intro μ ν x _ _
  have h := rectangle hU hβ hP μ ν (scaleSite L x) L L
    fun _ _ _ _ ↦ ⟨trivial, trivial, trivial, trivial⟩
  rw [hol_append, hol_append, Int.natAbs_natCast, natCast_zsmul, natCast_zsmul,
    ← scaleSite_unit, ← scaleSite_unit, ← scaleSite_add, ← scaleSite_add] at h
  rw [plaq_eq, straight_apply_eq_hol_segZ, straight_apply_eq_hol_segZ,
    straight_apply_eq_hol_segZ, straight_apply_eq_hol_segZ]
  refine (le_of_eq ?_).trans (h.trans_eq (by ring))
  congr 3
  group

end Config

namespace WilsonLoop

variable {G : GaugeGroup N} {L : ℕ}

/-! ### The straight transports of a gauge field with values in `G` -/

/-- **The straight transports** `c ↦ T_c(V)` of a gauge field with values in `G` of the lattice
with `L * n` sites per side, a gauge field of the lattice with `n` sites per side
([WL] `sec:coarse-loop`; `Config.straight`). -/
def GField.straight (L : ℕ) (V : GField G (L * n)) : GField G n :=
  fun μ y ↦ V.hol (refineBond L ⟨y, μ, true⟩)

@[simp]
theorem GField.toConfig_straight (V : GField G (L * n)) :
    (V.straight L).toConfig = V.toConfig.straight L := rfl

/-- The transport of the straight field along a path is the transport of the fine field along the
path read on the fine lattice (`Config.hol_straight`). -/
theorem GField.hol_straight [NeZero n] [NeZero (L * n)] (V : GField G (L * n))
    (γ : List (Bond n)) : (V.straight L).hol γ = V.hol (refinePath L γ) :=
  Subtype.ext (Config.hol_straight V.toConfig γ)

/-! ### The lattices `k` steps finer -/

/-- A path of the lattice with `n` sites per side, read on the lattice `k` steps finer
(`fineSize L n k` sites per side): each bond becomes the straight path of its `L^k` fine bonds
([WL], before `def:loop-ensemble`; `refinePath`, iterated along `fineSize`). -/
def refinePathPow (L : ℕ) : (k : ℕ) → List (Bond n) → List (Bond (fineSize L n k))
  | 0, γ => γ
  | k + 1, γ => refinePath L (refinePathPow L k γ)

@[simp] theorem refinePathPow_zero (γ : List (Bond n)) : refinePathPow L 0 γ = γ := rfl

theorem refinePathPow_succ (k : ℕ) (γ : List (Bond n)) :
    refinePathPow L (k + 1) γ = refinePath L (refinePathPow L k γ) := rfl

/-- A path of `P` bonds has `L^k P` bonds on the lattice `k` steps finer. -/
theorem length_refinePathPow (k : ℕ) (γ : List (Bond n)) :
    (refinePathPow L k γ).length = L ^ k * γ.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact (length_refinePath L (refinePathPow L k γ)).trans (by rw [ih, pow_succ]; ring)

/-- **The straight transports `T_c(V)` along the bonds of the lattice with `n` sites per side** of
a gauge field of the lattice `k` steps finer: the transports along the straight paths of the
`L^k` fine bonds ([WL] `lem:coarse-loop`). -/
def GField.straightPow (L : ℕ) : (k : ℕ) → GField G (fineSize L n k) → GField G n
  | 0 => id
  | k + 1 => fun V ↦ straightPow L k (V.straight L)

@[simp] theorem GField.straightPow_zero (V : GField G (fineSize L n 0)) :
    GField.straightPow L 0 V = V := rfl

theorem GField.straightPow_succ (k : ℕ) (V : GField G (fineSize L n (k + 1))) :
    GField.straightPow L (k + 1) V = GField.straightPow L k (V.straight L) := rfl

variable [NeZero L] [NeZero n]

/-- **The transport of the straight field of the lattice `k` steps coarser along a path is the
transport of the fine field along the path read on the fine lattice**: `T(V)(C) = V(C)`. -/
theorem GField.hol_straightPow (k : ℕ) (V : GField G (fineSize L n k)) (γ : List (Bond n)) :
    (GField.straightPow L k V).hol γ = V.hol (refinePathPow L k γ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (ih (V.straight L)).trans (GField.hol_straight (n := fineSize L n k) V _)

/-- The straight transport along a positive bond of the lattice `k` steps coarser is the transport
along the bond read on the fine lattice. -/
theorem GField.straightPow_apply (k : ℕ) (V : GField G (fineSize L n k)) (μ : Fin 4)
    (y : Site n) :
    GField.straightPow L k V μ y = V.hol (refinePathPow L k [⟨y, μ, true⟩]) := by
  rw [← GField.hol_straightPow, GField.hol_cons, GField.val_pos]
  exact (mul_one _).symm

/-- **The plaquettes of the straight field of the lattice `k` steps coarser** ([WL], the proof of
`lem:coarse-loop`): if the plaquettes of a gauge field are within `β` of `1`, the transports
around the plaquettes of the lattice `k` steps coarser are within `L^{2k} β` of `1`. -/
theorem GField.plaqBound_straightPow {β : ℝ} (hβ : 0 ≤ β) (k : ℕ)
    {V : GField G (fineSize L n k)} (hP : PlaqBound V.toConfig Set.univ β) :
    PlaqBound (GField.straightPow L k V).toConfig Set.univ ((L : ℝ) ^ (2 * k) * β) := by
  induction k generalizing β with
  | zero => simpa using hP
  | succ k ih =>
    have hP' : PlaqBound (GField.toConfig (n := fineSize L n k) (V.straight L)) Set.univ
        ((L : ℝ) ^ 2 * β) :=
      Config.plaqBound_straight (n := fineSize L n k) (L := L)
        (U := GField.toConfig (n := L * fineSize L n k) V) V.isGaugeField_toConfig hβ hP
    have h := ih (β := (L : ℝ) ^ 2 * β) (V := V.straight L) (by positivity) hP'
    rw [GField.straightPow_succ]
    convert h using 1
    ring

end WilsonLoop

end CoreLean
