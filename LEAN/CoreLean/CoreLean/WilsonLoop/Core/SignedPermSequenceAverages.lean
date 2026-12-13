import CoreLean.WalkAverageCharts
import CoreLean.WilsonLoop.Core.SequenceAveragesCovariance
import CoreLean.WilsonLoop.Core.SignedPermPairTransport
import CoreLean.WilsonLoop.Core.SignedPermRelativeAverage
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm

/-!
# The averages of a sequence under the isometries: `M^j`, `Q'`, `Q` and `𝖢^{(2)}`

Let `r : x ↦ P x + t` be an isometry of a sequence (upstream's `SignedPerm.IsoData`) and `U` a
configuration of the fine lattice with values in `G`.  The operators of the pairs at `U` and at
`rU` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:landau-operators`) read the
configuration through the averages of the Core (the ball of radius `r_G`, the logarithm `logU`):
the averaged configurations `M^j`, the averages `Q'` of `0`-forms and `Q` of `1`-forms
(`def:operators`), and the part `𝖢^{(2)}` of the second order of the remainder
(`def:relative-average-order`).  This file proves that they are carried by `r`:

* `M^j(rU) = r_j M^j(U)` on the whole lattice `T^{(j)}`, `r_j` the isometry of the level `j`
  (`lem:average`(iv) iterated; `SignedPerm.Mpow_inBall_config`);
* near `B₀ = 0`, the dimensionless forms `B^{(j)}` of `def:relative-average-order` at `(rU, rB₀)`
  are the transports of those at `(U, B₀)`, at the images of the bonds whose transports of `Q_j`
  are means at `U` (`MeanTransportsConeBond`; `SignedPerm.Bseq_config_eventually_of_cone`);
* hence `Q(rU) r_* = r_* Q(U)` and `𝖢^{(2)}(rU)(r_*·, r_*·) = r_* 𝖢^{(2)}(U)`, the derivatives
  at `0` of the covariance of `B^{(j)}` (`SignedPerm.Qseq_config_of_cone`,
  `SignedPerm.C2_config_of_cone`), and `Q'(rU) r_* = r_* Q'(U)`
  (`SignedPerm.Qpseq_config_of_cone`): the inputs `PairConcrete.Data.AveragesTransport` of the
  covariance of the operators (`SignedPerm.averagesTransport_of_hasMeanTransports`).

## Main statements

* `CoreLean.PairConcrete.hasFDerivAt_remMap_of_cone`: `D(A ↦ B^{(j)}(c))(0) = a_c (Q·)(c)` where
  the cone conditions hold at every bond of the layers.
* `CoreLean.RetainedSmallField.SignedPerm.Mpow_inBall_config`,
  `Bseq_config_eventually_of_cone`, `Qpcomp_config_of_cone`: the averages of the levels.
* `CoreLean.RetainedSmallField.SignedPerm.remMap_config_eventually`, `Qseq_config_of_cone`,
  `C2_config_of_cone`, `Qpseq_config_of_cone`: the averages of a sequence.
* `CoreLean.RetainedSmallField.SignedPerm.averagesTransport_of_hasMeanTransports`: the averages of
  two pairs of the Core at `U` and `rU` are intertwined by the transports.

## Implementation notes

* **The conditions.**  Upstream proves the analogue for its holomorphic averages under the cone
  conditions `SignedPerm.ConeQ`, `ConeQp` at both configurations, with the loops of the reflected
  bonds within `1/4` of `1` (`SignedPerm.Qseq_config_cone`, `Qpseq_config`, `BseqIso`).  Here
  the averages of the levels are carried on the whole lattice at a configuration with values in
  `G` (`lem:average`(iv)), and the relative averages from the conditions at `U` alone
  (`Core/SignedPermRelativeAverage.lean`).  The cone conditions at `rU` enter only to identify the
  derivative of `B^{(j)}` at `rU` with `Q(rU)` (`hasFDerivAt_remMap_of_cone`).
* **`Q'`.**  The transports read by `Q'_j` at a point are carried from one side when they are
  means at `U` (`GoodAt`, `SignedPerm.trans_config_of_goodAt`).  The cone condition of `Q'`
  (`MeanTransportsConeSite`) bounds the exponents of the transports only, not the quotients of the
  holonomies, so the covariance of `Q'` at a point of `𝐁` is stated under the cone condition of `Q`
  at a bond from the point, which contains the transports of the cone of `Q'` at the point
  (`SFCov.boxBond_self`).

## References

* Core, `lem:average`(iv), `def:operators`, `def:relative-average-order`,
  `def:landau-operators`(iii), `def:grid-maps`(iii) and the remark after it,
  `lem:permuted-grid-maps`, the proof of `thm:unit-lattice`(iv)(b).
-/

open Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SequenceIndex SequenceAverages SequenceOperators MultiscaleAverages RelativeAverage
  LatticePaths BlockPaths WilsonLoop

/-! ### The derivative of the dimensionless forms on the cones -/

namespace PairConcrete

/-- **`D(A ↦ B^{(j)}(c))(0) = a_c (QA)(c)` where the transports of `Q` are means** (Core,
`def:relative-average-order`, `eq:composite-linear-part`): if the cone condition of `Q` holds at
every bond of the layers (`MeanTransportsConeBond`), then at every bond `c` of the layers the
derivative at `0` of `A ↦ B^{(j)}(c)`, `B^{(0)} = a₀A`, is `a_c` times the value of `Q` at `c`
(upstream's `LocalLevels.remMap_hasFDerivAt_cone` on the family of the bonds with the cone
condition). -/
theorem hasFDerivAt_remMap_of_cone (S : SeqDom) {inN : GLN → Prop} {log : GLN → Mat}
    {U : Config N (SequenceAverages.N0 S)}
    (hc : ∀ c : LBond S,
      MeanTransportsConeBond (hS S) S.mT S.k inN log U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (c : LBond S) : HasFDerivAt (remMap S inN log U c) (RemainderLink.Lseq S inN log U c) 0 :=
  LocalLevels.remMap_hasFDerivAt_cone S inN log U
    (fun l ↦ {p | MeanTransportsConeBond (hS S) S.mT S.k inN log U l p.1 p.2})
    (fun _ _ _ _ hy ρ z h1 h2 ↦ hy.2.2.2.2 ρ z ⟨h1, h2⟩) hc
    (fun _ _ _ _ hy ↦ relLog_analyticAt hy.1 hy.2.1 hy.2.2.2.1) c

end PairConcrete

namespace RetainedSmallField.SignedPerm

variable (P : SignedPerm) {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-! ### The averages of the levels -/

section Levels

variable {h m k : ℕ}

/-- **`lem:average`(iv) for the iterated averages of the Core under the isometries**: for
translations `t_j` of the levels with `L t_{j+1} = t_j` (`j < J ≤ k`) and a configuration `U` with
values in `G`, `M^j(r₀U) = r_j M^j(U)` on the whole lattice `T^{(j)}`, `j ≤ J`, `r_j = (P, t_j)`,
for the average of `def:average` (the ball of radius `r_G`, the logarithm `logU`;
`Mcfg_inBall_config`, `isGField_Mpow_inBall`).  Upstream's `SignedPerm.Mpow_config` is the
analogue for its holomorphic averages, with the loops within `1/4` of `1`. -/
theorem Mpow_inBall_config (hr : G.IsLogRadius r) {J : ℕ} (hJ : J ≤ k)
    {t : ∀ j, Site (nn h m k j)} (ht : ∀ j < J, up h m k j (t (j + 1)) = t j)
    {U : Config N (nn h m k 0)} (hU : LatticeKappa.IsGField G U) :
    ∀ j ≤ J, Mpow h m k (Average.InBall r) Average.logU (P.config (t 0) U) j =
      P.config (t j) (Mpow h m k (Average.InBall r) Average.logU U j)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Mpow, Mpow, Mpow_inBall_config hr hJ ht hU j (by omega), ← ht j (by omega)]
    exact P.Mcfg_inBall_config hr j (by omega) (t (j + 1)) (isGField_Mpow_inBall hr (by omega) hU)

/-- **The dimensionless forms `B^{(j)}` are transported near `B₀ = 0` on the cones** (Core
`def:relative-average-order`, `def:grid-maps`(iii), `lem:permuted-grid-maps`): for translations
`t_j` of the levels with `L t_{j+1} = t_j`, a configuration `U` with values in `G` and a bond
`(κ, z)` of `T^{(j)}`, `j ≤ J`, whose cone condition of `Q_j` holds at `U`
(`MeanTransportsConeBond`), `B^{(j)}(r₀U; r₀B₀) = r_j B^{(j)}(U; B₀)` at the image of the bond,
for `B₀` near `0`, the transport `r_j` being taken at `M^j(U)`.  By induction: `B^{(j+1)}` at a
bond reads `B^{(j)}` on the box of the bond (`LocalLevels.relLog_restrict`), the box of the image
is the image of the box (`boxBond_iso`), `M^j(r₀U) = r_j M^j(U)` (`Mpow_inBall_config`), and the
relative average at the bond is carried from `U` (`relLog_config_cImg_of_goodAt`), the restriction
of `B^{(j)}` to the box tending to `0` with `B₀` (`PairConcrete.continuousAt_Bseq`).  Upstream's
`SignedPerm.Bseq_config_eventually` asks conditions at both configurations. -/
theorem Bseq_config_eventually_of_cone (hr : G.IsLogRadius r) {J : ℕ} (hJ : J ≤ k)
    {t : ∀ j, Site (nn h m k j)} (ht : ∀ j < J, up h m k j (t (j + 1)) = t j)
    {U : Config N (nn h m k 0)} (hU : LatticeKappa.IsGField G U) :
    ∀ j ≤ J, ∀ κ z, MeanTransportsConeBond h m k (Average.InBall r) Average.logU U j κ z →
      ∀ᶠ B₀ in 𝓝 (0 : Form1 N (nn h m k 0)),
        PairConcrete.Bseq h m k (Average.InBall r) Average.logU (P.config (t 0) U)
            (RetainedUnit.isoForm P (t 0) U B₀) j (P.bondImg (t j) (κ, z)).1
            (P.bondImg (t j) (κ, z)).2 =
          RetainedUnit.isoForm P (t j) (Mpow h m k (Average.InBall r) Average.logU U j)
            (PairConcrete.Bseq h m k (Average.InBall r) Average.logU U B₀ j)
            (P.bondImg (t j) (κ, z)).1 (P.bondImg (t j) (κ, z)).2
  | 0, _, _, _, _ => Eventually.of_forall fun _ ↦ rfl
  | j + 1, hj, κ, z, hcone => by
    classical
    obtain ⟨hg, hg', hin, hlg, hrest⟩ := hcone
    have hn := four_mul_add_two_le_nn h m k j (by omega)
    set V := Mpow h m k (Average.InBall r) Average.logU U j with hV
    have hVG : LatticeKappa.IsGField G V := isGField_Mpow_inBall hr (by omega) hU
    set R : Form1 N (nn h m k 0) → Form1 N (nn h m k j) := fun B₀ ↦
      restrictF (PairConcrete.Bseq h m k (Average.InBall r) Average.logU U B₀ j)
        (InBoxB (up h m k j z) h κ)
    -- the restriction of `B^{(j)}` to the box tends to `0`
    have hR : Tendsto R (𝓝 0) (𝓝 0) := by
      have hc := PairConcrete.continuousAt_restrictF_Bseq (y := up h m k j z) (κ := κ) U
        fun ρ w hb ↦ PairConcrete.continuousAt_Bseq U j (by omega) ρ w (hrest ρ w hb)
      have h0 : R 0 = 0 := by
        funext ρ w
        simp [R, restrictF, RemainderLink.Bseq_zero]
      rw [← h0]
      exact hc
    -- the covariance on the box, by induction
    have hIH : ∀ᶠ B₀ in 𝓝 (0 : Form1 N (nn h m k 0)), ∀ b : Fin 4 × Site (nn h m k j),
        BoxBond (up h m k j z) h κ b.1 b.2 →
        PairConcrete.Bseq h m k (Average.InBall r) Average.logU (P.config (t 0) U)
            (RetainedUnit.isoForm P (t 0) U B₀) j (P.bondImg (t j) b).1 (P.bondImg (t j) b).2 =
          RetainedUnit.isoForm P (t j) V
            (PairConcrete.Bseq h m k (Average.InBall r) Average.logU U B₀ j)
            (P.bondImg (t j) b).1 (P.bondImg (t j) b).2 := by
      refine eventually_all.2 fun b ↦ ?_
      by_cases hb : BoxBond (up h m k j z) h κ b.1 b.2
      · filter_upwards [Bseq_config_eventually_of_cone hr hJ ht hU j (by omega) b.1 b.2
          (hrest b.1 b.2 hb)] with B₀ hB₀ using fun _ ↦ hB₀
      · exact Eventually.of_forall fun _ hb' ↦ absurd hb' hb
    filter_upwards [hIH, hR.eventually (P.relLog_config_cImg_of_goodAt hr (t j) (up h m k j z)
      hVG κ h hg hg' hlg hin)] with B₀ hI hS
    have hfst : (P.bondImg (t (j + 1)) (κ, z)).1 = P.σ κ := by
      unfold bondImg
      split_ifs <;> rfl
    have hup : up h m k j (P.bondImg (t (j + 1)) (κ, z)).2 = P.cImg (t j) (up h m k j z) κ h := by
      rw [P.up_bondImg h m k j (by omega), ht j (by omega)]
    set c' := P.cImg (t j) (up h m k j z) κ h
    have hres : restrictF (PairConcrete.Bseq h m k (Average.InBall r) Average.logU
        (P.config (t 0) U) (RetainedUnit.isoForm P (t 0) U B₀) j) (InBoxB c' h (P.σ κ)) =
        restrictF (RetainedUnit.isoForm P (t j) V (R B₀)) (InBoxB c' h (P.σ κ)) := by
      funext ν w
      simp only [restrictF]
      split_ifs with hw
      · obtain ⟨b, hb'⟩ := (P.bondEquiv (t j)).surjective (ν, w)
        have e : P.bondImg (t j) b = (ν, w) := hb'
        have hbb : BoxBond (up h m k j z) h κ b.1 b.2 :=
          (P.boxBond_iso hn (t j) (up h m k j z) κ b).1 (by rw [e]; exact hw)
        have h1 := hI b hbb
        have e1 := P.isoForm_at_bondImg (t j) V
          (PairConcrete.Bseq h m k (Average.InBall r) Average.logU U B₀ j) b
        have e2 := P.isoForm_at_bondImg (t j) V (R B₀) b
        rw [e] at h1 e1 e2
        rw [h1, e1, e2]
        simp only [R, RelativeAverage.restrictF_box_apply _ hbb]
      · rfl
    rw [P.isoForm_at_bondImg]
    change relLog (Mpow h m k (Average.InBall r) Average.logU (P.config (t 0) U) j)
        (PairConcrete.Bseq h m k (Average.InBall r) Average.logU (P.config (t 0) U)
          (RetainedUnit.isoForm P (t 0) U B₀) j)
        (up h m k j (P.bondImg (t (j + 1)) (κ, z)).2) (P.bondImg (t (j + 1)) (κ, z)).1 h =
      if P.neg κ then -Ad (Mcfg h m k (Average.InBall r) Average.logU j V κ z)⁻¹
        (relLog V (PairConcrete.Bseq h m k (Average.InBall r) Average.logU U B₀ j)
          (up h m k j z) κ h)
      else relLog V (PairConcrete.Bseq h m k (Average.InBall r) Average.logU U B₀ j)
        (up h m k j z) κ h
    rw [hup, hfst, P.Mpow_inBall_config hr hJ ht hU j (by omega),
      LocalLevels.relLog_restrict hn (P.config (t j) V), hres,
      ← LocalLevels.relLog_restrict hn (P.config (t j) V), hS,
      Mcfg_apply_eq_avgM_of_loopsIn (log := Average.logU) hin fun _ _ ↦ rfl,
      LocalLevels.relLog_restrict hn V
        (PairConcrete.Bseq h m k (Average.InBall r) Average.logU U B₀ j)]

/-- **`Q'_j` is transported on the cones** (Core `def:operators`(i), `eq:block-average`, the
remark after `def:grid-maps`): for translations `t_j` of the levels with `L t_{j+1} = t_j`, a
configuration `U` with values in `G` and a bond `(κ, z)` of `T^{(j)}`, `j ≤ J`, whose cone
condition of `Q_j` holds at `U`, `Q'_j(r₀U)(r₀λ)(r_j z) = Q'_j(U)(λ)(z)`.  The cone of `Q_j` at
the bond contains the transports read by `Q'_j` at `z`: those of the block of `z`, and the cones
of the bonds `(κ, w)` from the points `w` of the block (`SFCov.boxBond_self`); they
are carried from `U` (`trans_config_of_goodAt`), and `M^j(r₀U) = r_j M^j(U)`
(`Mpow_inBall_config`).  Upstream's `SignedPerm.Qpcomp_config_at` asks conditions at both
configurations. -/
theorem Qpcomp_config_of_cone (hr : G.IsLogRadius r) {J : ℕ} (hJ : J ≤ k)
    {t : ∀ j, Site (nn h m k j)} (ht : ∀ j < J, up h m k j (t (j + 1)) = t j)
    {U : Config N (nn h m k 0)} (hU : LatticeKappa.IsGField G U) (lam : Form0 N (nn h m k 0)) :
    ∀ j ≤ J, ∀ κ z, MeanTransportsConeBond h m k (Average.InBall r) Average.logU U j κ z →
      Qpcomp h m k (Average.InBall r) Average.logU (P.config (t 0) U) j (P.iso0 (t 0) lam)
          (P.apply z + t j) =
        Qpcomp h m k (Average.InBall r) Average.logU U j lam z
  | 0, _, _, z, _ => P.iso0_apply_iso (t 0) lam z
  | j + 1, hj, κ, z, hcone => by
    have hn := four_mul_add_two_le_nn h m k j (by omega)
    set V := Mpow h m k (Average.InBall r) Average.logU U j
    set Y := Qpcomp h m k (Average.InBall r) Average.logU U j lam
    have hs : ∑ x : Pts h, Ad (trans (P.config (t j) V) (P.apply (up h m k j z) + t j) h x)
        (Qpcomp h m k (Average.InBall r) Average.logU (P.config (t 0) U) j (P.iso0 (t 0) lam)
          (ofs (P.apply (up h m k j z) + t j) (offP h x))) =
        ∑ x : Pts h, Ad (trans V (up h m k j z) h x) (Y (ofs (up h m k j z) (offP h x))) := by
      refine (Fintype.sum_equiv (P.ptsEquiv h) _ _ fun x ↦ ?_).symm
      simp only [ptsEquiv, Equiv.coe_fn_mk]
      rw [P.trans_config_of_goodAt (t j) (up h m k j z) V h x hcone.1, offP_ptsP, ofs_add_right,
        ← P.apply_ofs, Qpcomp_config_of_cone hr hJ ht hU lam j (by omega) κ _
          (hcone.2.2.2.2 κ _ (SFCov.boxBond_self _ h hn κ x))]
    change blockAvg (Mpow h m k (Average.InBall r) Average.logU (P.config (t 0) U) j)
        (Qpcomp h m k (Average.InBall r) Average.logU (P.config (t 0) U) j (P.iso0 (t 0) lam))
        (up h m k (j) (P.apply z + t (j + 1))) h = blockAvg V Y (up h m k j z) h
    rw [P.Mpow_inBall_config hr hJ ht hU j (by omega), P.up_iso' h m k j (by omega),
      ht j (by omega)]
    unfold blockAvg
    rw [hs]

end Levels

/-! ### The averages of a sequence -/

section Sequence

variable (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)

include hd in
/-- The translations `t_j` of the levels of an isometry of a sequence satisfy `L t_{j+1} = t_j`
below `J`. -/
private theorem up_levelTrans_of_isoData :
    ∀ j < J, up (hS S) S.mT S.k j (levelTrans S (j + 1) t) = levelTrans S j t :=
  fun _ hj ↦ up_levelTrans S hj hd.le_k t hd.mem

/-- **The dimensionless forms at a bond of the layers are transported near `A = 0`** (Core
`def:relative-average-order`, `def:grid-maps`(iii), `lem:permuted-grid-maps`): at a bond `c` of
the layers whose cone condition of `Q` holds at `U` (values in `G`),
`B^{(j)}(rU; a₀ r_*A)(rc) = w_c B^{(j)}(U; a₀A)(c)` for `A` near `0`, the weight `w_c` of the
transport of the functions on the bonds of the layers at the averages `M^j(U)`
(`lbWeight`; `Bseq_config_eventually_of_cone`). -/
theorem remMap_config_eventually (hr : G.IsLogRadius r) {U : Config N (SequenceAverages.N0 S)}
    (hU : LatticeKappa.IsGField G U) {c : LBond S}
    (hc : MeanTransportsConeBond (hS S) S.mT S.k (Average.InBall r) Average.logU U c.1.1 c.1.2.2
      (crd S c.1.1 c.1.2.1)) :
    PairConcrete.remMap S (Average.InBall r) Average.logU (P.config t U) (P.lbEquiv S hd c) ∘
        P.isoFormCLE t U =ᶠ[𝓝 0]
      (P.lbWeight S (Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U)
          c).toContinuousLinearEquiv ∘
        PairConcrete.remMap S (Average.InBall r) Average.logU U c := by
  have hj : c.1.1 ≤ J := hd.lev _ c.2
  have hB := P.Bseq_config_eventually_of_cone hr hd.le_k (t := fun j ↦ levelTrans S j t)
    (up_levelTrans_of_isoData P S hd) hU
    c.1.1 hj c.1.2.2 (crd S c.1.1 c.1.2.1) hc
  simp only [levelTrans_zero] at hB
  have hs : Tendsto (fun A : Form1 N (SequenceAverages.N0 S) ↦ PairConcrete.aC S • A) (𝓝 0)
      (𝓝 0) := by
    simpa using
      (continuous_const_smul (PairConcrete.aC S)).tendsto (0 : Form1 N (SequenceAverages.N0 S))
  filter_upwards [hs.eventually hB] with A hA
  have e : PairConcrete.aC S • RetainedUnit.isoForm P t U A =
      RetainedUnit.isoForm P t U (PairConcrete.aC S • A) :=
    ((P.isoFormL t U).map_smul _ _).symm
  simp only [Function.comp_apply, isoFormCLE_apply, PairConcrete.remMap,
    LinearEquiv.coe_toContinuousLinearEquiv', lbWeight_apply, e]
  change PairConcrete.Bseq _ _ _ _ _ _ _ c.1.1
      (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).1
      (crd S c.1.1 (RetainedGauge.levelPoint S c.1.1
        (P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1)).2)) = _
  rw [RetainedInteriorStraddling.levelCoordinates S (hj.trans hd.le_k), hA, isoForm_at_bondImg]

/-- **`Q` is transported** (Core `def:operators`(ii), `def:grid-maps`(iii),
`lem:permuted-grid-maps`): at a configuration `U` with values in `G` at which the cone conditions
of `Q` hold at every bond of the layers, at `U` and at `rU`, `Q(rU) r_*A = r_* Q(U) A`, the
transport of the functions on the bonds of the layers being taken at the averages `M^j(U)`.  Both
sides are derivatives at `0` of the dimensionless forms (`hasFDerivAt_remMap_of_cone`), which are
intertwined near `0` (`remMap_config_eventually`;
`ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp`). -/
theorem Qseq_config_of_cone (hr : G.IsLogRadius r) {U : Config N (SequenceAverages.N0 S)}
    (hU : LatticeKappa.IsGField G U)
    (hc : ∀ c : LBond S, MeanTransportsConeBond (hS S) S.mT S.k (Average.InBall r) Average.logU U
      c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hc' : ∀ c : LBond S, MeanTransportsConeBond (hS S) S.mT S.k (Average.InBall r)
      Average.logU (P.config t U) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (A : Form1 N (SequenceAverages.N0 S)) :
    Qseq S (Average.InBall r) Average.logU (P.config t U) (P.isoFormCLE t U A) =
      P.lbTransport S hd (Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U)
        (Qseq S (Average.InBall r) Average.logU U A) := by
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  rw [lbTransport_apply_lbEquiv]
  have e := ContinuousLinearEquiv.fderiv_apply_of_comp_eventuallyEq_comp _ _
    (P.remMap_config_eventually S hd hr hU (hc c)) A
  rw [map_zero, (PairConcrete.hasFDerivAt_remMap_of_cone S hc' _).fderiv,
    (PairConcrete.hasFDerivAt_remMap_of_cone S hc c).fderiv, RemainderLink.Lseq_apply,
    RemainderLink.Lseq_apply, LinearEquiv.coe_toContinuousLinearEquiv', map_smul] at e
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 c.ac_pos.ne') e

/-- **`𝖢^{(2)}` is transported** (Core `def:landau-operators`(iii), `def:relative-average-order`,
`lem:permuted-grid-maps`): at a configuration `U` with values in `G` at which the cone conditions
of `Q` hold at every bond of the layers,
`𝖢^{(2)}(rU)(r_*A₁, r_*A₂) = r_* 𝖢^{(2)}(U)(A₁, A₂)`, the transport of the functions on the bonds
of the layers being taken at the averages `M^j(U)`: the second derivative at `0` of the
covariance of the dimensionless forms (`remMap_config_eventually`;
`ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp`, with no differentiability
at `rU`). -/
theorem C2_config_of_cone (hr : G.IsLogRadius r) {U : Config N (SequenceAverages.N0 S)}
    (hU : LatticeKappa.IsGField G U)
    (hc : ∀ c : LBond S, MeanTransportsConeBond (hS S) S.mT S.k (Average.InBall r) Average.logU U
      c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (A₁ A₂ : Form1 N (SequenceAverages.N0 S)) :
    PairConcrete.C2 S (Average.InBall r) Average.logU (P.config t U) (P.isoFormCLE t U A₁)
        (P.isoFormCLE t U A₂) =
      P.lbTransport S hd (Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U)
        (PairConcrete.C2 S (Average.InBall r) Average.logU U A₁ A₂) := by
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  rw [lbTransport_apply_lbEquiv]
  have e := ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp _ _
    (P.remMap_config_eventually S hd hr hU (hc c)) A₁ A₂
  rw [map_zero, LinearEquiv.coe_toContinuousLinearEquiv'] at e
  simp only [PairConcrete.C2, LinearMap.mk₂_apply]
  rw [e, map_smul]
  rfl

/-- **`Q'` is transported** (Core `def:operators`(i), the remark after `def:grid-maps`): at a
configuration `U` with values in `G` at which every point `y` of `𝐁` is the first end of a bond
of `T^{(j(y))}` with the cone condition of `Q` at `U`, `Q'(rU) r_*λ = r_* Q'(U) λ`
(`Qpcomp_config_of_cone`). -/
theorem Qpseq_config_of_cone (hr : G.IsLogRadius r) {U : Config N (SequenceAverages.N0 S)}
    (hU : LatticeKappa.IsGField G U)
    (hB : ∀ y : BPt S, ∃ κ, MeanTransportsConeBond (hS S) S.mT S.k (Average.InBall r)
      Average.logU U y.1.1 κ (crd S y.1.1 y.1.2))
    (lam : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S (Average.InBall r) Average.logU (P.config t U) (P.iso0LE t lam) =
      P.isoBLE S hd (Qpseq S (Average.InBall r) Average.logU U lam) := by
  funext y'
  obtain ⟨y, rfl⟩ := (P.bpEquiv S hd).surjective y'
  have hj : y.1.1 ≤ J := hd.levB _ y.2
  obtain ⟨κ, hκ⟩ := hB y
  have hQ := P.Qpcomp_config_of_cone hr hd.le_k (t := fun j ↦ levelTrans S j t)
    (up_levelTrans_of_isoData P S hd) hU lam y.1.1 hj
    κ _ hκ
  simp only [levelTrans_zero] at hQ
  rw [isoBLE_apply, P.isoB_img, Qpseq_apply, iso0LE_apply]
  change Qpcomp (hS S) S.mT S.k _ _ _ y.1.1 _
      (crd S y.1.1 (RetainedGauge.levelPoint S y.1.1
        (P.apply (crd S y.1.1 y.1.2) + levelTrans S y.1.1 t))) = _
  rw [RetainedInteriorStraddling.levelCoordinates S (hj.trans hd.le_k), hQ, Qpseq_apply]

/-- **The averages of two pairs of the Core at `U` and `rU` are intertwined by the transports**
(Core `def:operators`, `def:landau-operators`(iii), `lem:average`(iv), `def:grid-maps`(iii) and
the remark after it, `lem:permuted-grid-maps`): for pairs `d`, `d'` with the averages of the Core
(the ball of radius `r_G`, the logarithm `logU`), at configurations `U` with values in `G` and
`rU`, whose operators read means (`Data.HasMeanTransports`), and such that every point of `𝐁` is
the first end of a bond whose transports of `Q` are means at `U`, the transports of the `0`-forms,
of the `1`-forms at `U`, of the functions on `𝐁` and of the functions on the bonds of the layers
at the averages `M^j(U)` intertwine `Q'`, `Q` and `𝖢^{(2)}` at `d` and `d'`.

The hypothesis `hB` is there because the point condition `Data.HasMeanTransports.layerPoint`
bounds only the exponents of the transports at the centres of the blocks, not the quotients of
their holonomies, so it does not make the transports read by `Q'` means; the covariance of `Q'`
uses instead the cone condition of `Q` at a bond from each point of `𝐁`
(`Qpseq_config_of_cone`).  On the old sequence of the torus `hB` holds, every point of `𝐁`
starting a bond of the layers (`WilsonLoop.isLayerBond_torusOldSeq_of_mem_detSet`). -/
theorem averagesTransport_of_hasMeanTransports (hr : G.IsLogRadius r)
    {d d' : PairConcrete.Data S N} (hin : d.inN = Average.InBall r) (hlog : d.log = Average.logU)
    (hin' : d'.inN = Average.InBall r) (hlog' : d'.log = Average.logU)
    (hU : LatticeKappa.IsGField G d.U) (hU' : d'.U = P.config t d.U) (hm : d.HasMeanTransports)
    (hm' : d'.HasMeanTransports)
    (hB : ∀ y : BPt S, ∃ κ, MeanTransportsConeBond (hS S) S.mT S.k d.inN d.log d.U y.1.1 κ
      (crd S y.1.1 y.1.2)) :
    d.AveragesTransport d' (P.iso0LE t) (P.isoFormCLE t d.U).toLinearEquiv (P.isoBLE S hd)
      (P.lbTransport S hd (Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU d.U)) := by
  obtain ⟨inN, log, U, J₀, aa, Ω⟩ := d
  obtain ⟨inN', log', U', J₀', aa', Ω'⟩ := d'
  obtain ⟨hlb, -⟩ := hm
  obtain ⟨hlb', -⟩ := hm'
  simp only at hin hlog hin' hlog' hU hU' hlb hlb' hB ⊢
  subst hin hlog hin' hlog' hU'
  exact ⟨P.Qpseq_config_of_cone S hd hr hU hB, P.Qseq_config_of_cone S hd hr hU hlb hlb',
    P.C2_config_of_cone S hd hr hU hlb⟩

end Sequence

end RetainedSmallField.SignedPerm

end CoreLean
