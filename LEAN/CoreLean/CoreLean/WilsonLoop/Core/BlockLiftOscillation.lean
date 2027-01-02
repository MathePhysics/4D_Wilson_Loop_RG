module

public import CoreLean.WilsonLoop.Core.FormDefectCurlExtension
public import CoreLean.WilsonLoop.Core.TwoRunAverages
import CoreLean.WilsonLoop.Core.AverageStepCongr

/-!
# The oscillation of a field over the blocks of one step

The block average `Q'(V)` followed by the transported block-constant lift `𝓛'` replaces a field on
a block by the transports of its mean. So `(1 - 𝓛'Q')f` is at most the oscillation of `f` over the
block, up to the transports of the average.

## Main statements

* `LatticePaths.isShortest_stair`: a staircase path through all four coordinates is a shortest path,
  if its offsets are less than half the size of the torus.
* `RelativeAverage.norm_Ad_trans_sub_le`: the value of `f` at a site of a block, moved to the centre
  by the mean transport, against the value at the centre.
* `SequenceOperators.norm_sub_blockLift_QpStep_le`: the bound of `(1 - 𝓛'Q')f` on a block, for a
  gauge field.
* `MultiscaleAverages.IsCollarExtension.norm_sub_blockLift_QpStep_le`: the same for a field which
  agrees with a gauge field near the block.
* `MultiscaleAverages.IsCollarExtension.isU_trans`: the mean transports of such a field are
  unitary on the blocks of the cut-off domain.

## Implementation notes

The oscillation is measured from the centre of the block along shortest paths. The mean transport
is compared with the holonomy of its first staircase path, which is a shortest path. The source
compares the transports with the identity in the gauge of a cube.

## References

Supplement `prop:form-defect`, `def:two-local-sequences`(iv). Core `eq:block-average`,
`def:block-paths`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open AxialReference BlockHolonomies BlockPaths Blocks LatticePaths MultiscaleAverages
  RelativeAverage SequenceOperators Transports WilsonLoop

variable {N : ℕ}

/-! ### Staircase paths -/

/-- A staircase path through the four coordinates (Core `def:block-paths`(i)) is a shortest path,
if each offset is less than half the size of the torus. -/
theorem LatticePaths.isShortest_stair {n : ℕ} [NeZero n] (y : Site n) {m : Fin 4 → ℤ}
    (hm : ∀ σ, 2 * (m σ).natAbs < n) {l : List (Fin 4)} (hl : l.Perm [0, 1, 2, 3]) :
    IsShortest y (ofs y m) (stair y m l 0) := by
  obtain ⟨hc, he⟩ := chain_endpt_stair y m l 0
  rw [ofs_zero] at hc he
  rw [zero_add, offs_perm m hl] at he
  refine ⟨isPath_of_chain _ _ hc, (pend_eq_endpt _ _).trans he, ?_⟩
  have hd (σ : Fin 4) : cd (y σ - ofs y m σ) = (m σ).natAbs := by
    rw [cd_sub_comm, show ofs y m σ - y σ = (m σ : ZMod n) from add_sub_cancel_left _ _]
    exact cd_intCast_eq (by have := hm σ; omega)
  simp only [d1, hd, length_stair, (hl.map _).sum_eq, Fin.sum_univ_four, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- A path of the family `𝐆(y, x)` (Core `def:block-paths`) is a shortest path. -/
theorem BlockPaths.isShortest_stair_offP {n : ℕ} [NeZero n] {h : ℕ} (hn : 2 * h + 1 ≤ n)
    (y : Site n) (x : Pts h) (Γ : Ords (offP h x)) :
    IsShortest y (ofs y (offP h x)) (stair y (offP h x) (ordG h x Γ) 0) :=
  isShortest_stair y (fun σ ↦ by have := offP_inM h x σ; omega) (ordG_perm h x Γ)

/-! ### The oscillation over a block -/

section Gauge

variable {h : ℕ}

/-- The mean transports of a block are unitary if its plaquettes are small (Core `def:group-mean`).
The smallness is that of `norm_trans_sub_holG_le`. -/
theorem RelativeAverage.isU_trans_of_isGaugeField {n : ℕ} [NeZero n] {V : Config N n}
    (hV : V.IsGaugeField) {y : Site n} {ω : ℝ} (hP : PlaqBoundHS V (RegB y h) ω)
    (hω : √N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ 1 / 1024) (q : Pts h) : IsU (trans V y h q) := by
  refine RetainedUnit.trans_unitary (G := RetainedUnit.unitaryGauge) hV
    (goodAt_of_plaqBoundHS hV hP ?_) q
  push_cast at hω
  linarith

/-- The value of `f` at a site of a block, moved to the centre by the mean transport, is within the
oscillation `K` of `f` along shortest paths and a curvature term of the value at the centre
(Supplement `prop:form-defect`, Core `eq:block-average`). -/
theorem RelativeAverage.norm_Ad_trans_sub_le {n : ℕ} [NeZero n] (hn : 2 * h + 1 ≤ n)
    {V : Config N n} (hV : V.IsGaugeField) {y : Site n} {ω : ℝ} (hω₀ : 0 ≤ ω)
    (hP : PlaqBoundHS V (RegB y h) ω) (hω : √N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ 1 / 1024)
    {f : Form0 N n} {K M : ℝ} (hM : ∀ z ∈ RegB y h, ‖f z‖ ≤ M)
    (hK : ∀ z ∈ RegB y h, ∀ γ, IsShortest y z γ → ‖Ad (V.hol γ) (f z) - f y‖ ≤ K) (q : Pts h) :
    ‖Ad (trans V y h q) (f (ofs y (offP h q))) - f y‖ ≤
      K + 24 * √N * (2 * h + 1 : ℕ) ^ 2 * ω * M := by
  have hz : ofs y (offP h q) ∈ RegB y h := ⟨_, offP_inM h q, rfl⟩
  have h₁ := norm_Ad_sub_Ad_le (isU_trans_of_isGaugeField hV hP hω q)
    (show IsU (holG V y h q (firstG h q)) from hol_isU hV _) (f (ofs y (offP h q)))
  have h₂ := norm_trans_sub_holG_le hV hP hω₀ hω q
  have h₃ := hK _ hz _ (isShortest_stair_offP hn y q (firstG h q))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (h₁.trans ?_) h₃).trans_eq (add_comm _ _))
  calc _ ≤ 2 * (12 * √N * (2 * h + 1 : ℕ) ^ 2 * ω) * M := by
        gcongr
        exact hM _ hz
    _ = _ := by ring

end Gauge

/-- **The block lift of the block average** (Supplement `prop:form-defect`, the operator
`1 - 𝓛'Q'₁`): on the block of `y`, `(1 - 𝓛'Q'(V))f` is at most twice the oscillation `K` of `f`
along the shortest paths from the centre and a multiple of the plaquettes `ω` times the supremum
`M` of `f`. -/
theorem SequenceOperators.norm_sub_blockLift_QpStep_le [NeZero N] {h m k j : ℕ} (hj : j < k)
    (hn : 2 * h + 1 ≤ nn h m k j) {V : Config N (nn h m k j)} (hV : V.IsGaugeField)
    {y : Site (nn h m k (j + 1))} {ω : ℝ} (hω₀ : 0 ≤ ω)
    (hP : PlaqBoundHS V (RegB (up h m k j y) h) ω)
    (hω : √N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ 1 / 1024) {f : Form0 N (nn h m k j)} {K M : ℝ}
    (hM : ∀ z ∈ RegB (up h m k j y) h, ‖f z‖ ≤ M)
    (hK : ∀ z ∈ RegB (up h m k j y) h, ∀ γ, IsShortest (up h m k j y) z γ →
      ‖Ad (V.hol γ) (f z) - f (up h m k j y)‖ ≤ K) (q : Pts h) :
    ‖f (ofs (up h m k j y) (offP h q)) -
        blockLift h m k j V (QpStep h m k j V f) (ofs (up h m k j y) (offP h q))‖ ≤
      2 * K + 48 * √N * (2 * h + 1 : ℕ) ^ 2 * ω * M := by
  let o := up h m k j y
  let E := K + 24 * √N * (2 * h + 1 : ℕ) ^ 2 * ω * M
  have hT (p : Pts h) : IsU (trans V o h p) := isU_trans_of_isGaugeField hV hP hω p
  have near (p : Pts h) : ‖Ad (trans V o h p) (f (ofs o (offP h p))) - f o‖ ≤ E :=
    norm_Ad_trans_sub_le hn hV hω₀ hP hω hM hK p
  have hmean : ‖QpStep h m k j V f y - f o‖ ≤ E := by
    have hL : ((2 * h + 1 : ℕ) : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
    have e : QpStep h m k j V f y - f o = (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ •
        ∑ p, (Ad (trans V o h p) (f (ofs o (offP h p))) - f o) := by
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, card_pts,
        ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, inv_smul_smul₀ hL, QpStep_apply, blockAvg]
    rw [e]
    exact norm_mean_pts_le near
  have e : f (ofs o (offP h q)) - Ad (trans V o h q)⁻¹ (QpStep h m k j V f y) =
      Ad (trans V o h q)⁻¹
        (Ad (trans V o h q) (f (ofs o (offP h q))) - QpStep h m k j V f y) := by
    rw [Ad_sub, ← Ad_mul, inv_mul_cancel, Ad_one]
  rw [blockLift_apply_ofs hj, e, SupportCont.opNorm_Ad_unitary (hT q).inv]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f o) _).trans
    ((add_le_add (near q) ((norm_sub_rev _ _).trans_le hmean)).trans_eq ?_)
  ring

/-! ### Fields with a unitary extension from the collar -/

section Collar

variable {h m k j : ℕ} {U V : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
  {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ}

/-- The block of a site of the cut-off domain lies in the collar. -/
theorem MultiscaleAverages.IsCollarExtension.mem_of_mem_regB [NeZero N]
    (H : IsCollarExtension U V W D Y ω) {y : Site (nn h m k (j + 1))} (hy : y ∈ D)
    {z : Site (nn h m k j)} (hz : z ∈ RegB (up h m k j y) h) : z ∈ Y := by
  obtain ⟨v, hv, rfl⟩ := hz
  exact H.collar y hy _
    ((GridMaps.dinf_ofs_self_le _ fun σ ↦ abs_le.2 (hv σ)).trans (by omega))

/-- On the blocks of the cut-off domain the field and its extension have the same mean
transports. -/
theorem MultiscaleAverages.IsCollarExtension.trans_eq [NeZero N] (hn : 4 * h + 2 ≤ nn h m k j)
    (H : IsCollarExtension U V W D Y ω) {y : Site (nn h m k (j + 1))} (hy : y ∈ D) (q : Pts h) :
    trans U (up h m k j y) h q = trans V (up h m k j y) h q :=
  trans_local hn (fun μ z hz hz' ↦ H.eqOn (μ, z) (mem_bondsIn.2
    ⟨H.mem_of_mem_regB hy (mem_regB_of_bm hz), H.mem_of_mem_regB hy (mem_regB_of_bm hz')⟩)) q

/-- The mean transports of a field which has a unitary extension with small plaquettes from the
collar are unitary on the blocks of the cut-off domain (Core `def:group-mean`). -/
theorem MultiscaleAverages.IsCollarExtension.isU_trans [NeZero N] (hn : 4 * h + 2 ≤ nn h m k j)
    (H : IsCollarExtension U V W D Y ω) (hω : √N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ 1 / 1024)
    {y : Site (nn h m k (j + 1))} (hy : y ∈ D) (q : Pts h) :
    IsU (trans U (up h m k j y) h q) := by
  rw [H.trans_eq hn hy]
  exact isU_trans_of_isGaugeField H.isGaugeField
    (H.plaqBound.mono (fun _ ↦ H.mem_of_mem_regB hy) le_rfl) hω q

/-- The same bound of `(1 - 𝓛'Q'(U))f` (Supplement `prop:form-defect`) for a field `U` which has a
unitary extension from the collar of the cut-off domain `D`, on the blocks of `D`. -/
theorem MultiscaleAverages.IsCollarExtension.norm_sub_blockLift_QpStep_le [NeZero N]
    (hj : j < k) (hn : 4 * h + 2 ≤ nn h m k j) (H : IsCollarExtension U V W D Y ω) (hω₀ : 0 ≤ ω)
    (hω : √N * (4 * (2 * h + 1 : ℕ) ^ 2 * ω) ≤ 1 / 1024)
    {y : Site (nn h m k (j + 1))} (hy : y ∈ D) {f : Form0 N (nn h m k j)} {K M : ℝ}
    (hM : ∀ z ∈ RegB (up h m k j y) h, ‖f z‖ ≤ M)
    (hK : ∀ z ∈ RegB (up h m k j y) h, ∀ γ, IsShortest (up h m k j y) z γ →
      ‖Ad (U.hol γ) (f z) - f (up h m k j y)‖ ≤ K) (q : Pts h) :
    ‖f (ofs (up h m k j y) (offP h q)) -
        blockLift h m k j U (QpStep h m k j U f) (ofs (up h m k j y) (offP h q))‖ ≤
      2 * K + 48 * √N * (2 * h + 1 : ℕ) ^ 2 * ω * M := by
  have hdist {z} (hz : z ∈ RegB (up h m k j y) h) : dinf z (up h m k j y) ≤ h := by
    obtain ⟨v, hv, rfl⟩ := hz
    exact GridMaps.dinf_ofs_self_le _ fun σ ↦ abs_le.2 (hv σ)
  have hP : PlaqBoundHS V (RegB (up h m k j y) h) ω :=
    H.plaqBound.mono (fun _ ↦ H.mem_of_mem_regB hy) le_rfl
  rw [blockLift_apply_ofs hj, H.trans_eq hn hy,
    QpStep_congr_of_dinf_le hn H.eqOn fun z hz ↦ H.collar y hy z (hz.trans (by omega)),
    ← blockLift_apply_ofs hj]
  refine SequenceOperators.norm_sub_blockLift_QpStep_le hj (by omega) H.isGaugeField hω₀ hP hω hM
    (fun z hz γ hγ ↦ ?_) q
  have hlen : γ.length ≤ 12 * (2 * h + 1) := by
    have h₁ := d1_le_four_dinf (up h m k j y) z
    have h₂ := hdist hz
    rw [dinf_comm] at h₂
    rw [hγ.2.2]
    omega
  rw [← hol_congr_of_chain H.eqOn (isPath_chain hγ.1)
    fun x hx ↦ H.collar y hy x (hx.trans hlen)]
  exact hK z hz γ hγ

end Collar

end CoreLean
