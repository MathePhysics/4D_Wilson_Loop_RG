module

public import CoreLean.SBW59
public import CoreLean.WilsonLoop.Core.TwoRunCloseProducts
public import CoreLean.WilsonLoop.Core.TwoRunOneCube
import CoreLean.BlockInverseIV
import CoreLean.LocalUnitsProof
import CoreLean.WilsonLoop.Core.FieldBlockInterpolation
import CoreLean.WilsonLoop.Core.SourceSplitGauge
import CoreLean.WilsonLoop.Core.TwoRunLocalAverages
import CoreLean.WilsonLoop.Core.TwoRunRealFamilies

/-!
# The scalar terms of one cube of two runs

The terms of one cube of the walk expansions of `G'` and of the inverse of the block operator
`(Q'G'²Q'^*)^{-1}` are the local operators `a₀² h_□ G'_□ h_□` and `h_□ C_□ h_□` of the local
sequence of the cube `□`.  This file compares them in two runs (Supplement
`lem:two-run-one-cube`(iii)).  The defect of `a₀² h_□ G'_□ h_□` is measured in the block norm of the
fields with the exponent `β`, and gains `(a₀/a_n)^η` by the interpolation of
`lem:two-run-one-cube`(e) between its supremum and its Hölder quotient with the exponent
`β₀ = ½(1 + β)` of run B.  The block inverse acts on data, which carry no Hölder quotient.

## Main definitions

* `scalarCubeTerm`: the term `a₀² h_□ G'_□ h_□` of the walk `(□)` of the expansion of `G'`.

## Main statements

* `exists_close_scalarCube`: the families `a₀² h_□ G'_□ h_□` of the two runs are close, with the
  gain `(a₀/a_n)^η`.
* `exists_close_blockCube`: the families `h_□ C_□ h_□` of the two runs are close, with the gain
  `(a₀/a_n)^η`.
* `UniformlyOnTwoRuns.mono_const`: a uniform statement passes to a consequence with a constant which
  is a function of the block size of the walks and of the old constant.

## Implementation notes

* The two closeness statements rest on three estimates of one cube, stated as named theorems: the
  supremum of the defect of the scalar term (`exists_norm_scalarCube_defect_le`, the Galerkin
  estimate of Supplement `prop:data-operators`(i) and the commutators with `h_□`), the block norms
  of its two terms at the exponent `β₀` (`exists_scalarCube_blockNorm_le`, Core `thm:walks`(iii) and
  the constant `C_Π` of `lem:two-run-calculus`), and the defect of the entries of the block inverse
  (`exists_norm_blockCube_defect_le`, Supplement `prop:data-operators`(iii)).  The interpolation
  (`TwoRunWalkSetting.fieldKind_blk_sub_le_oneCubeExp`) and the locality of the defects are proved
  here.
* The maps `Π` on data are the identity and the partition functions of the two runs agree at the
  sites of run A, so the defect of `h_□ C_□ h_□` is that of the entries of `C_□`.

## References

* Supplement `lem:two-run-one-cube`(c)–(e), (iii), `prop:data-operators`(i), (iii),
  `def:two-run-families`.
* Core `thm:walks`(iii), `lem:scalar-block-inverse-walks`, `lem:scalar-walk-expansion`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies TwoRunWalkSetting

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Uniform statements -/

/-- **A uniform statement passes to a consequence with a new constant and a new rate**
(Supplement `def:two-run-families`): the constant may be any function of the block size `L^{mM}` of
the walks and of the old constant, and the rate any function of the old rate, since all of them are
fixed before the runs.  The consequence may use the conditions of the setting. -/
theorem UniformlyOnTwoRuns.mono_const [NeZero N] {G : GaugeGroup N} {L RW RX : ℕ} {β : ℝ}
    {P Q : TwoRunWalkSetting N → (C δ γ : ℝ) → Prop} (h : UniformlyOnTwoRuns G L RW RX β P)
    (F : ℕ → ℝ → ℝ) (hF : ∀ mM C, 0 < C → 0 < F mM C) (r : ℝ → ℝ) (hr : ∀ δ, 0 < δ → 0 < r δ)
    (hPQ : ∀ {W : TwoRunWalkSetting N} {m₀ e₀ mM : ℕ} {C δ γ cc cE : ℝ},
      W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ → 0 < C → 0 < δ → P W C δ γ →
        Q W (F mM C) (r δ) γ) :
    UniformlyOnTwoRuns G L RW RX β Q := by
  obtain ⟨m₀, e₀, mw, c, δ, hc, hδ, h⟩ := h
  refine ⟨m₀, e₀, mw, c, r δ, hc, hr δ hδ, fun mM hmM ↦ ?_⟩
  obtain ⟨C, hC, γ₀, hγ₀, h⟩ := h mM hmM
  exact ⟨F mM C, hF mM C hC, γ₀, hγ₀, fun cc cE γ h₁ h₂ h₃ h₄ h₅ h₆ W hW ↦
    hPQ hW hC hδ (h cc cE γ h₁ h₂ h₃ h₄ h₅ h₆ W hW)⟩

/-! ### Fields which vanish near a block -/

/-- **The block norm of a field vanishes at `y`** if the field vanishes on the enlarged block
`Δ̃(y)` and at the forward neighbours of its sites (Core `def:block-bounds`(ii)). -/
theorem retainedBlockNorm_field_eq_zero [NeZero N] {S : SeqDom}
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) {k : ℕ}
    {u : Fin k → Site (SequenceAverages.N0 S) → Mat} {y : Bp S}
    (hu : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      ∀ i, u i x = 0 ∧ ∀ μ, u i (x + unit _ μ) = 0) :
    retainedBlockNorm U β (.field k) u y = 0 := by
  have hD {x} (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) (i : Fin k) (μ : Fin 4) :
      Dfw (a0 S : ℂ) U μ (u i) x = 0 := by
    simp [Dfw, (hu x hx i).1, (hu x hx i).2 μ, Ad]
  have hblk {x} (hx : x ∈ blockOf y) : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
    exact_mod_cast SFBounds.dinf_lt_of_blk S hx
  refine le_antisymm ((retainedBlockNorm_field_le (M₀ := 0) (M₁ := 0) (M₂ := 0) le_rfl le_rfl
    le_rfl (fun i x hx ↦ ?_) (fun i μ x hx ↦ ?_) fun i μ x hx x' hx' _ γ _ ↦ ?_).trans_eq
      (by norm_num)) (field_nonneg U β u y)
  · rw [(hu x (hblk hx) i).1, norm_zero, mul_zero]
  · rw [hD (hblk hx) i μ, norm_zero]
  · simp [hD hx i μ, hD hx' i μ, Ad]

/-! ### The scalar term of one cube -/

section Term

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {e m' : ℕ}
  (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) {ΩD : Set (Tor (ellT S.L S.mT))}
  (hD : GridDirichlet S hM hR ΩD)

/-- **The scalar term `a₀² h_□ G'_□ h_□` of one cube** (Core `thm:walks`(iii), the term of the walk
`(□)` of the expansion of `G'`; Supplement `lem:two-run-one-cube`(iii)): the local propagator of the
cube, compressed to its cutoff, between two partition functions. -/
def scalarCubeTerm (q : DCube hD) (Φ : Quad S N) :
    Form0 N (SequenceAverages.N0 S) →L[ℂ] Form0 N (SequenceAverages.N0 S) :=
  LinearMap.toContinuousLinearMap (((a0 S : ℝ) : ℂ) ^ 2 • (hCDir S hM hR hD q.1 *
    CompressedInverse.cinv (SmallFieldDecay.piD (scalarCubeDir hM hR hme heM hD q.1))
      (scalarCubeOp hM hR hme heM hD Φ.U q.1) * hCDir S hM hR hD q.1))

/-- The value of the scalar term of one cube at a site. -/
theorem scalarCubeTerm_apply (q : DCube hD) (Φ : Quad S N) (f : Form0 N (SequenceAverages.N0 S))
    (x : Site (SequenceAverages.N0 S)) :
    scalarCubeTerm hme heM hD q Φ f x = (((a0 S : ℝ) : ℂ) ^ 2 * hWDir S hM hR hD q.1 x) •
      CompressedInverse.cinv (SmallFieldDecay.piD (scalarCubeDir hM hR hme heM hD q.1))
        (scalarCubeOp hM hR hme heM hD Φ.U q.1) (hCDir S hM hR hD q.1 f) x := by
  rw [mul_smul]
  rfl

/-- The scalar term of a cube vanishes where the partition function `h_□` does. -/
theorem scalarCubeTerm_eq_zero (q : DCube hD) (Φ : Quad S N) (f : Form0 N (SequenceAverages.N0 S))
    {x : Site (SequenceAverages.N0 S)} (hx : hWDir S hM hR hD q.1 x = 0) :
    scalarCubeTerm hme heM hD q Φ f x = 0 := by
  rw [scalarCubeTerm_apply, hx, Complex.ofReal_zero, mul_zero, zero_smul]

/-- The scalar term of a cube reads its argument where the partition function `h_□` does not
vanish. -/
theorem scalarCubeTerm_congr (q : DCube hD) (Φ : Quad S N) {f f' : Form0 N (SequenceAverages.N0 S)}
    (h : ∀ x, hWDir S hM hR hD q.1 x ≠ 0 → f x = f' x) :
    scalarCubeTerm hme heM hD q Φ f = scalarCubeTerm hme heM hD q Φ f' := by
  have hf : hCDir (N := N) S hM hR hD q.1 f = hCDir S hM hR hD q.1 f' := funext fun x ↦ by
    change (hWDir S hM hR hD q.1 x : ℂ) • f x = (hWDir S hM hR hD q.1 x : ℂ) • f' x
    by_cases hx : hWDir S hM hR hD q.1 x = 0
    · simp [hx]
    · rw [h x hx]
  funext x
  rw [scalarCubeTerm_apply, scalarCubeTerm_apply, hf]

end Term

/-! ### The term of one cube of the block inverse -/

section Block

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM}
  {hR : 12 * S.L ≤ S.R} {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
  {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- The value of the term of one cube of the block inverse at a site: the restriction `P_𝐁`, the
projection `blockSiteCorner` to retained values, and the local block inverse of the cube between two
partition functions. -/
theorem sbiI_comp_PB_apply (q : DCube hD) (Φ : Quad S N) (f : Site (SequenceAverages.N0 S) → Mat)
    (x : Site (SequenceAverages.N0 S)) :
    (sbiI hG hme heM hD q Φ).comp (PB S N) f x = (hWDir S hM hR hD q.1 x : ℂ) •
      blockDirichletLocalInv hM hR hme heM hD hG Φ.U q.1
        (hCDir S hM hR hD q.1 (blockSiteCorner hG S (S.ef ⁻¹' ΩD) (PB S N f))) x := by
  change oneCubeT _ q.1 Φ (PB S N f) x = _
  rw [oneCubeT, dite_eq_left q.2]
  rfl

/-- The term of one cube of the block inverse vanishes where the partition function `h_□` does. -/
theorem sbiI_comp_PB_eq_zero (q : DCube hD) (Φ : Quad S N) (f : Site (SequenceAverages.N0 S) → Mat)
    {x : Site (SequenceAverages.N0 S)} (hx : hWDir S hM hR hD q.1 x = 0) :
    (sbiI hG hme heM hD q Φ).comp (PB S N) f x = 0 := by
  rw [sbiI_comp_PB_apply, hx, Complex.ofReal_zero, zero_smul]

/-- The term of one cube of the block inverse reads its argument where the partition function
`h_□` does not vanish. -/
theorem sbiI_comp_PB_congr (q : DCube hD) (Φ : Quad S N) {f f' : Site (SequenceAverages.N0 S) → Mat}
    (h : ∀ x, hWDir S hM hR hD q.1 x ≠ 0 → f x = f' x) :
    (sbiI hG hme heM hD q Φ).comp (PB S N) f = (sbiI hG hme heM hD q Φ).comp (PB S N) f' := by
  have hf : hCDir (N := N) S hM hR hD q.1 (blockSiteCorner hG S (S.ef ⁻¹' ΩD) (PB S N f)) =
      hCDir S hM hR hD q.1 (blockSiteCorner hG S (S.ef ⁻¹' ΩD) (PB S N f')) := funext fun x ↦ by
    change ((hWDir S hM hR hD q.1 x : ℝ) : ℂ) • blockSiteCorner hG S (S.ef ⁻¹' ΩD) (PB S N f) x =
      ((hWDir S hM hR hD q.1 x : ℝ) : ℂ) • blockSiteCorner hG S (S.ef ⁻¹' ΩD) (PB S N f') x
    by_cases hx : hWDir S hM hR hD q.1 x = 0
    · simp [hx]
    · rw [blockSiteCorner_apply, blockSiteCorner_apply]
      simp [PB, h x hx]
  funext x
  rw [sbiI_comp_PB_apply, sbiI_comp_PB_apply, hf]

end Block

/-! ### Sites near the cube -/

namespace TwoRunWalkSetting

variable {W : TwoRunWalkSetting N} {q : DCube W.hD} {q' : DCube W.hD'}

/-- **The sites which the block norm at a point outside `□̃⁵` reads lie outside `□̃⁰`.** -/
theorem not_mem_enl_zero_of_dinf_le {y x : Site (SequenceAverages.N0 W.A)} (hy : y ∉ enl q.1 5)
    (hx : Blocks.dinf x y ≤ W.A.L ^ W.n + 1) : x ∉ enl q.1 0 := by
  intro hx0
  apply hy
  rw [mem_enl_iff] at hx0 ⊢
  have h₁ : dist (W.A.ef x) (W.A.ef y) ≤ 2 * sp W.A.L W.A.k W.n := by
    rw [dist_ef_eq, show sp W.A.L W.A.k W.n = (W.A.L : ℝ) ^ W.n * a0 W.A from rfl]
    have hK : (1 : ℝ) ≤ (W.A.L : ℝ) ^ W.n := one_le_pow₀ (by exact_mod_cast W.A.Lpos)
    have hx' : (Blocks.dinf x y : ℝ) ≤ (W.A.L : ℝ) ^ W.n + 1 := by exact_mod_cast hx
    nlinarith [a0_pos W.A]
  have h₂ := dist_triangle_left (W.A.ef y) (centre q) (W.A.ef x)
  have h₃ := W.twelve_mul_sp_le_sM
  have h₄ := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
  push_cast at hx0 ⊢
  linarith

/-- The partition function of run B vanishes near the sites of run A outside `□̃⁰`. -/
theorem hWDir_fine_eq_zero (hL : 28 ≤ W.A.L) (hq : IsSameCube W.sh q.1 q'.1)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∉ enl q.1 0)
    {z : Site (SequenceAverages.N0 W.sh.fine)}
    (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 20 * a0 W.A) :
    hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 (h2D_eq_zero_of_dist_le hL hq hx hz)

/-- **The defect of the scalar terms vanishes outside `□̃⁰`.** -/
theorem scalarCube_defect_eq_zero (hL : 28 ≤ W.A.L) (hq : IsSameCube W.sh q.1 q'.1)
    (f : Form0 N (SequenceAverages.N0 W.sh.fine)) {x : Site (SequenceAverages.N0 W.A)}
    (hx : x ∉ enl q.1 0) :
    W.sh.scalarMap W.Φ.U (scalarCubeTerm W.hme W.heM' W.hD' q' W.Φ f) x -
      scalarCubeTerm W.hme W.heM W.hD q W.ΦA (W.sh.scalarMap W.Φ.U f) x = 0 := by
  rw [scalarCubeTerm_eq_zero _ _ _ _ _ _ (hWDir_zero_of_not_mem0 W.hD hx), sub_zero,
    W.sh.scalarMap_congr W.Φ.U (l' := 0) fun z hz ↦ scalarCubeTerm_eq_zero _ _ _ _ _ _
      (hWDir_fine_eq_zero hL hq hx (hz.trans (by linarith [a0_pos W.A]))), map_zero]
  rfl

end TwoRunWalkSetting

/-! ### The estimates of one cube -/

variable [NeZero N] (G : GaugeGroup N) (hG : G.LieInput)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (β : ℝ)

include hG hconn in
/-- **The supremum of the defect of the scalar terms of one cube** (Supplement
`lem:two-run-one-cube`(c), (d), (iii), the Galerkin error of `prop:data-operators`(i)): it is at
most `C (a₀/a_n)^{β₀} a_n²` times the supremum of the source on `□̃⁵`.  By the first identity of
`eq:one-cube-defects` the defect is `[Π, h_□] G'^B h_□ + h_□ D_{G'} h_□ + h_□ G'^A [Π, h_□]`, the
commutators cost `a₀/a_n` (`exists_norm_commutator_h2D_le` for `h_□²`), and the Galerkin error
`D_{G'}` costs `L^{-β₀ n} a_n²` (`exists_two_run_data_bounds`, on the local sequences of the cube by
`SeqDom.IsLocalShift.cubeShift_dir`). -/
theorem exists_norm_scalarCube_defect_le [CompactSpace G.carrier] (hL : 28 ≤ L) (hβ : 0 < β)
    (hβ' : β < 1) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C _ _ ↦
      ∀ (q : DCube W.hD) (q' : DCube W.hD'), IsSameCube W.sh q.1 q'.1 →
      enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y → ∀ (f : Form0 N (SequenceAverages.N0 W.sh.fine)) (M : ℝ),
      0 ≤ M →
      (∀ z : Bp W.sh.fine, z.1 ∈ enl q'.1 5 → (sourceKind (N := N)).blk W.Φ.U f z ≤ M) →
      ∀ x, ‖W.sh.scalarMap W.Φ.U (scalarCubeTerm W.hme W.heM' W.hD' q' W.Φ f) x -
          scalarCubeTerm W.hme W.heM W.hD q W.ΦA (W.sh.scalarMap W.Φ.U f) x‖ ≤
        C * W.gain ^ upperExp β * sp W.A.L W.A.k W.n ^ 2 * M := by
  sorry

include hG hconn in
/-- **The block norms of the two scalar terms of one cube at the exponent `β₀`** (Supplement
`lem:two-run-one-cube`(e), (iii)): both fields of run A are at most `C a_n` times the supremum of
the source on `□̃⁵`, in the block norms with the exponent `β₀ = ½(1 + β)`.  This is the bound of the
term of one cube of Core `lem:scalar-walk-expansion` (`scalar_walk_expansion_T`) at the exponent
`β₀` in each run, and the constant `C_Π` of Supplement `lem:two-run-calculus` for `Q'₁`
(`exists_scalarMap_blockNorm_le`). -/
theorem exists_scalarCube_blockNorm_le [CompactSpace G.carrier] (hL : 28 ≤ L) (hβ : 0 < β)
    (hβ' : β < 1) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C _ _ ↦
      ∀ (q : DCube W.hD) (q' : DCube W.hD'), IsSameCube W.sh q.1 q'.1 →
      enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y → ∀ (f : Form0 N (SequenceAverages.N0 W.sh.fine)) (M : ℝ),
      0 ≤ M →
      (∀ z : Bp W.sh.fine, z.1 ∈ enl q'.1 5 → (sourceKind (N := N)).blk W.Φ.U f z ≤ M) →
      ∀ z : Bp W.A,
        (fieldKind (upperExp β)).blk W.ΦA.U
          (W.sh.scalarMap W.Φ.U (scalarCubeTerm W.hme W.heM' W.hD' q' W.Φ f)) z ≤
            C * sp W.A.L W.A.k W.n * M ∧
        (fieldKind (upperExp β)).blk W.ΦA.U
          (scalarCubeTerm W.hme W.heM W.hD q W.ΦA (W.sh.scalarMap W.Φ.U f)) z ≤
            C * sp W.A.L W.A.k W.n * M := by
  sorry

/-- **The defect of the entries of the block inverse of one cube** (Supplement
`lem:two-run-one-cube`(iii), `prop:data-operators`(iii), `eq:data-defect-core`): at every point of
`𝐁` it is at most `C (a₀/a_n)^{β₀} a_n^{-4}` times the supremum of the data on `□̃⁵`.  The maps `Π`
on data are the identity and the partition functions of the two runs agree, so the defect is that
of the entries of `C_□` (`exists_two_run_data_bounds`, on the local sequences of the cube by
`SeqDom.IsLocalShift.cubeShift_dir`). -/
theorem exists_norm_blockCube_defect_le [CompactSpace G.carrier] (hL : 28 ≤ L) (hβ : 0 < β)
    (hβ' : β < 1) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C _ _ ↦
      ∀ (q : DCube W.hD) (q' : DCube W.hD'), IsSameCube W.sh q.1 q'.1 →
      enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ (f : Site (SequenceAverages.N0 W.sh.fine) → Mat) (M : ℝ), 0 ≤ M →
      (∀ z : Bp W.sh.fine, z.1 ∈ enl q'.1 5 → ‖f z.1‖ ≤ M) →
      ∀ y : Bp W.A,
        ‖W.sh.pointMap ((sbiI hG W.hme W.heM' W.hD' q' W.Φ).comp (PB W.sh.fine N) f) y.1 -
          (sbiI hG W.hme W.heM W.hD q W.ΦA).comp (PB W.A N) (W.sh.pointMap f) y.1‖ ≤
        C * W.gain ^ upperExp β * sp W.A.L W.A.k W.n ^ (-4 : ℤ) * M := by
  sorry

/-! ### The families of one cube -/

/-- The exponent `η` is at most `β₀`. -/
theorem oneCubeExp_le_upperExp (hβ : 0 < β) (hβ' : β < 1) : oneCubeExp β ≤ upperExp β := by
  unfold oneCubeExp upperExp
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `2η = β₀(β₀ - β)/(1 + β₀)`: the exponent of the interpolation. -/
theorem two_mul_oneCubeExp : upperExp β * ((upperExp β - β) / (1 + upperExp β)) =
    2 * oneCubeExp β := by
  rw [oneCubeExp, mul_div_assoc', mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]

/-- **The interpolation of one cube** (Supplement `lem:two-run-one-cube`(e), with the exponents
`β₀ = ½(1 + β)` and `η` of one cube): if two fields of run A have block norms at most `C a_n M` with
the exponent `β₀` near `y`, and differ by at most `C (a₀/a_n)^{β₀} a_n² M` near `y`, then the block
norm of their difference at `y` with the exponent `β` is at most `38 C (a₀/a_n)^η a_n M`. -/
theorem TwoRunWalkSetting.fieldKind_blk_sub_le_oneCubeExp {W : TwoRunWalkSetting N}
    (hU : W.ΦA.U.IsGaugeField) (hβ : 0 < β) (hβ' : β < 1) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    {u v : Form0 N (SequenceAverages.N0 W.A)} {y : Bp W.A}
    (hu : ∀ z : Bp W.A, Blocks.dinf z.1 y.1 ≤ 2 * W.A.L ^ W.n →
      (fieldKind (upperExp β)).blk W.ΦA.U u z ≤ C * sp W.A.L W.A.k W.n * M)
    (hv : ∀ z : Bp W.A, Blocks.dinf z.1 y.1 ≤ 2 * W.A.L ^ W.n →
      (fieldKind (upperExp β)).blk W.ΦA.U v z ≤ C * sp W.A.L W.A.k W.n * M)
    (huv : ∀ x, Blocks.dinf x y.1 ≤ 3 * W.A.L ^ W.n →
      ‖u x - v x‖ ≤ C * W.gain ^ upperExp β * sp W.A.L W.A.k W.n ^ 2 * M) :
    (fieldKind β).blk W.ΦA.U (u - v) y ≤
      38 * C * W.gain ^ oneCubeExp β * sp W.A.L W.A.k W.n * M := by
  have hg := W.gain_pos
  have hsp := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
  have hb₀ : β ≤ upperExp β := by unfold upperExp; linarith
  have hτ : 0 ≤ W.gain ^ upperExp β := Real.rpow_nonneg hg.le _
  have hτ₁ : W.gain ^ upperExp β ≤ 1 := Real.rpow_le_one hg.le W.gain_le_one (by linarith)
  have hb : 0 ≤ C * sp W.A.L W.A.k W.n * M := by positivity
  have hi := W.torus.isFull.retainedBlockNorm_field_sub_le_interp hU (y := y) (k := 1) hβ hb₀ hτ
    hτ₁ (b := 2 * (C * sp W.A.L W.A.k W.n * M)) (by positivity) (u := fun _ ↦ u) (v := fun _ ↦ v)
    (fun z hz ↦ (hu z hz).trans (by linarith)) (fun z hz ↦ (hv z hz).trans (by linarith))
    fun _ x hx ↦ by
      have h₀ : 0 ≤ C * W.gain ^ upperExp β * sp W.A.L W.A.k W.n ^ 2 * M := by positivity
      refine (huv x hx).trans ?_
      calc _ ≤ 2 * (C * W.gain ^ upperExp β * sp W.A.L W.A.k W.n ^ 2 * M) := by linarith
        _ = _ := by ring
  refine hi.trans ?_
  have hpow : (W.gain ^ upperExp β) ^ ((upperExp β - β) / (1 + upperExp β)) ≤
      W.gain ^ oneCubeExp β := by
    rw [← Real.rpow_mul hg.le, two_mul_oneCubeExp]
    exact Real.rpow_le_rpow_of_exponent_ge hg W.gain_le_one
      (by linarith [oneCubeExp_nonneg hβ hβ'])
  calc 19 * (W.gain ^ upperExp β) ^ ((upperExp β - β) / (1 + upperExp β)) *
        (2 * (C * sp W.A.L W.A.k W.n * M))
      ≤ 19 * W.gain ^ oneCubeExp β * (2 * (C * sp W.A.L W.A.k W.n * M)) := by gcongr
    _ = _ := by ring

include hG hconn in
/-- **The scalar terms `a₀² h_□ G'_□ h_□` of one cube of the two runs are close, with the gain
`(a₀/a_n)^η`** (Supplement `lem:two-run-one-cube`(iii), (e)): the supremum of the defect is
`O((a₀/a_n)^{β₀} a_n²)`, its two terms have block norms `O(a_n)` at the exponent `β₀`, and the
interpolation bounds its block norm at the exponent `β` with `(a₀/a_n)^{2η} a_n`. -/
theorem exists_close_scalarCube [CompactSpace G.carrier] (hL : 28 ≤ L) (hβ : 0 < β)
    (hβ' : β < 1) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C δ _ ↦
      W.IsClose sourceKind (fieldKind β) (W.sh.scalarMap W.Φ.U) (W.sh.scalarMap W.Φ.U)
        (walkZ W.hD (200 * L)) (scalarCubeTerm W.hme W.heM W.hD)
        (walkZ W.hD' (200 * L)) (scalarCubeTerm W.hme W.heM' W.hD') 1 C (oneCubeExp β) δ := by
  refine ((exists_norm_scalarCube_defect_le G hG hconn L β hL hβ hβ').and
    (fun {W C C' _ _ _} _ hCC _ _ h q q' hq hY f M hM₀ hM x ↦ (h q q' hq hY f M hM₀ hM x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC
        (Real.rpow_nonneg W.gain_pos.le _)) (sq_nonneg _)) hM₀))
    (fun {W C C' _ _ _} _ hCC _ _ h q q' hq hY f M hM₀ hM z ↦
      have hle : C * sp W.A.L W.A.k W.n * M ≤ C' * sp W.A.L W.A.k W.n * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC
          (SeqDom.sp_pos W.A.Lpos W.n).le) hM₀
      ⟨(h q q' hq hY f M hM₀ hM z).1.trans hle, (h q q' hq hY f M hM₀ hM z).2.trans hle⟩)
    (exists_scalarCube_blockNorm_le G hG hconn L β hL hβ hβ')).mono_const
    (fun mM C ↦ max (Real.exp (48 * (L : ℝ) ^ mM)) (38 * C))
    (fun _ _ _ ↦ lt_max_of_lt_left (Real.exp_pos _)) (fun δ ↦ min δ 1)
    (fun _ hδ ↦ lt_min hδ one_pos) fun {W m₀ e₀ mM C δ γ cc cE} hW hC _ H ↦ ?_
  obtain ⟨H₁, H₂⟩ := H
  have hLA : 28 ≤ W.A.L := hL.trans_eq hW.L_eq.symm
  have hC₀ : 0 ≤ max (Real.exp (48 * (L : ℝ) ^ mM)) (38 * C) :=
    (Real.exp_pos _).le.trans (le_max_left _ _)
  refine (isClose_walkZ (C := max (Real.exp (48 * (L : ℝ) ^ mM)) (38 * C))
    (by rw [hW.L_eq, hW.mM_eq]; exact le_max_left _ _) (fun U f y ↦ supSet_nonneg' _ _)
    (fun q q' hq hY f f' hff ↦ ?_) (fun q q' hq hY f y hy ↦ ?_)
    fun q q' hq hY f y hy M hM ↦ ?_).mono (fun U f y ↦ supSet_nonneg' _ _) hC₀ le_rfl le_rfl
      (min_le_right δ 1)
  · -- the defect reads the source on `□̃⁵`
    have hf (z) (hz : z ∈ enl q'.1 5) : f z = f' z := by
      have h := congrFun hff z
      simpa [sourceKind, hz] using h
    rw [scalarCubeTerm_congr _ _ _ q' W.Φ fun z hz ↦ hf z (enl_mono q'.1 (Nat.zero_le 5)
        (not_not.1 fun h ↦ hz (hWDir_zero_of_not_mem0 W.hD' h))),
      scalarCubeTerm_congr _ _ _ q W.ΦA (f' := W.sh.scalarMap W.Φ.U f') fun x hx ↦
        W.sh.scalarMap_congr W.Φ.U fun z hz ↦ hf z (enl_mono q'.1 (by norm_num)
          (mem_enl_fine_of_dist_le hLA hq (not_not.1 fun h ↦ hx (hWDir_zero_of_not_mem0 W.hD h))
            (hz.trans (by linarith [a0_pos W.A]))))]
  · -- the defect vanishes at the blocks outside `□̃⁵`
    refine retainedBlockNorm_field_eq_zero _ _ fun x hx _ ↦ ⟨?_, fun μ ↦ ?_⟩
    · rw [W.torus.isFull.sc_eq] at hx
      exact scalarCube_defect_eq_zero hLA hq f (not_mem_enl_zero_of_dinf_le hy (by omega))
    · rw [W.torus.isFull.sc_eq] at hx
      have h₁ := Blocks.dinf_triangle (x + unit _ μ) x y.1
      have h₂ := dinf_add_unit x μ
      exact scalarCube_defect_eq_zero hLA hq f (not_mem_enl_zero_of_dinf_le hy (by omega))
  · -- the interpolation between the supremum and the block norms at the exponent `β₀`
    have hM₀ := nonneg_of_blk_le (fun z ↦ supSet_nonneg' _ _) hq hy hM
    refine (TwoRunWalkSetting.fieldKind_blk_sub_le_oneCubeExp β
      (W.sh.isGaugeField_averageMap hW.gauge.gauge) hβ hβ' hC.le hM₀
      (fun z _ ↦ (H₂ q q' hq hY f M hM₀ hM z).1) (fun z _ ↦ (H₂ q q' hq hY f M hM₀ hM z).2)
      fun x _ ↦ H₁ q q' hq hY f M hM₀ hM x).trans ?_
    have := Real.rpow_nonneg W.gain_pos.le (oneCubeExp β)
    have := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
    rw [zpow_one]
    gcongr
    exact le_max_right _ _

/-- **The terms `h_□ C_□ h_□` of one cube of the block inverse of the two runs are close, with the
gain `(a₀/a_n)^η`** (Supplement `lem:two-run-one-cube`(iii)): the maps `Π` on data are the identity,
and the defect of the entries of `C_□` is `O((a₀/a_n)^{β₀} a_n^{-4})`.  The term of each run is
`h_□ C_□ h_□` after the restriction `P_𝐁` to the points of `𝐁` and the projection `blockSiteCorner`
to retained values (`sbiI_comp_PB_apply`), acting on site functions. -/
theorem exists_close_blockCube [CompactSpace G.carrier] (hL : 28 ≤ L) (hβ : 0 < β)
    (hβ' : β < 1) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C δ _ ↦
      W.IsClose pointDataKind pointDataKind W.sh.pointMap W.sh.pointMap
        (cubeWalk W.hD (200 * L) 0 (Nat.zero_le _))
        (fun q Ψ ↦ (sbiI hG W.hme W.heM W.hD q Ψ).comp (PB W.A N))
        (cubeWalk W.hD' (200 * L) 0 (Nat.zero_le _))
        (fun q Ψ ↦ (sbiI hG W.hme W.heM' W.hD' q Ψ).comp (PB W.sh.fine N))
        (-4) C (oneCubeExp β) δ := by
  refine (exists_norm_blockCube_defect_le G hG L β hL hβ hβ').mono_const
    (fun mM C ↦ max (Real.exp (48 * (L : ℝ) ^ mM)) C)
    (fun _ _ _ ↦ lt_max_of_lt_left (Real.exp_pos _)) (fun δ ↦ min δ 1)
    (fun _ hδ ↦ lt_min hδ one_pos) fun {W m₀ e₀ mM C δ γ cc cE} hW hC _ H ↦ ?_
  have hC₀ : 0 ≤ max (Real.exp (48 * (L : ℝ) ^ mM)) C :=
    (Real.exp_pos _).le.trans (le_max_left _ _)
  refine (isClose_walkZ (C := max (Real.exp (48 * (L : ℝ) ^ mM)) C)
    (by rw [hW.L_eq, hW.mM_eq]; exact le_max_left _ _) (fun _ _ _ ↦ norm_nonneg _)
    (fun q q' hq hY f f' hff ↦ ?_) (fun q q' hq hY f y hy ↦ ?_)
    fun q q' hq hY f y hy M hM ↦ ?_).mono (fun _ _ _ ↦ norm_nonneg _) hC₀ le_rfl le_rfl
      (min_le_right δ 1)
  · -- the defect reads the data on `□̃⁵`
    have hf (z) (hz : z ∈ enl q'.1 5) : f z = f' z := by
      have h := congrFun hff z
      simpa [pointDataKind, hz] using h
    rw [sbiI_comp_PB_congr hG _ _ _ q' W.Φ fun z hz ↦ hf z (enl_mono q'.1 (Nat.zero_le 5)
        (not_not.1 fun h ↦ hz (hWDir_zero_of_not_mem0 W.hD' h))),
      sbiI_comp_PB_congr hG _ _ _ q W.ΦA (f' := W.sh.pointMap f') fun x hx ↦ by
        rw [W.sh.pointMap_apply f (W.sh.ef_fineBase x), W.sh.pointMap_apply f' (W.sh.ef_fineBase x)]
        exact hf _ (enl_mono q'.1 (Nat.zero_le 5) ((hq.mem_enl_iff_of_ef_eq 0
          (W.sh.ef_fineBase x)).2 (not_not.1 fun h ↦ hx (hWDir_zero_of_not_mem0 W.hD h))))]
  · -- the defect vanishes outside `□̃⁰`
    have h0 : y.1 ∉ enl q.1 0 := fun h ↦ hy (enl_mono q.1 (Nat.zero_le 5) h)
    have h0' : W.sh.fineBase y.1 ∉ enl q'.1 0 :=
      fun h ↦ h0 ((hq.mem_enl_iff_of_ef_eq 0 (W.sh.ef_fineBase y.1)).1 h)
    change ‖W.sh.pointMap _ y.1 - _‖ = 0
    rw [W.sh.pointMap_apply _ (W.sh.ef_fineBase y.1),
      sbiI_comp_PB_eq_zero _ _ _ _ _ _ _ (hWDir_zero_of_not_mem0 W.hD' h0'),
      sbiI_comp_PB_eq_zero _ _ _ _ _ _ _ (hWDir_zero_of_not_mem0 W.hD h0), sub_zero, norm_zero]
  · -- the bound, with `(a₀/a_n)^{β₀} ≤ (a₀/a_n)^η`
    have hM₀ := nonneg_of_blk_le (fun z ↦ norm_nonneg _) hq hy hM
    have hg := W.gain_pos
    have hsp := zpow_pos (SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n) (-4)
    refine (H q q' hq hY f M hM₀ hM y).trans ?_
    have hpow : W.gain ^ upperExp β ≤ W.gain ^ oneCubeExp β :=
      Real.rpow_le_rpow_of_exponent_ge hg W.gain_le_one (oneCubeExp_le_upperExp β hβ hβ')
    have := Real.rpow_nonneg hg.le (upperExp β)
    calc C * W.gain ^ upperExp β * sp W.A.L W.A.k W.n ^ (-4 : ℤ) * M
        ≤ C * W.gain ^ oneCubeExp β * sp W.A.L W.A.k W.n ^ (-4 : ℤ) * M := by gcongr
      _ ≤ _ := by
          have := Real.rpow_nonneg hg.le (oneCubeExp β)
          gcongr
          exact le_max_right _ _

end CoreLean.WilsonLoop
