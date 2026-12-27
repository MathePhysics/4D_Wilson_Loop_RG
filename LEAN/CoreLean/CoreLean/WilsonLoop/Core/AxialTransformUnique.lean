module

public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.GaugedMoveCovariance
public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.ProductForm

/-!
# The transformation between two axial gauges

A small move `e^{ia₀A}U` of a field `U` in the axial gauge is transformed into the axial gauge by
the transformation of `def:gauged-move`, which is explicit and close to `1`.  The transformations
of one configuration into the axial gauge differ on a block by a constant on the left, so that
every such transformation which is `1` on the determining set is close to `1`.

In `lem:collar-flow` and `lem:chain-link` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) the base
`W₀ = U_{Y'}(𝖵_{W₀})^{g₀}` has such a transformation `g₀⁻¹`, and the proof of
`prop:second-configuration` uses that it is close to `1`: there it is "the axial gauge at the pair",
which is `1` for `𝐔 = U`.  Here the bound is proved, in terms of the constant `τ₀` of the base.

That a gauged move is in the axial gauge if its base is, is `DomainSeq.axialOnBlock_gaugedMove`,
under the condition that the transports of the averages of the two configurations are defined.  Here
this condition is derived, block by block, from the smallness of the move.

## Main statements

* `CoreLean.RetainedVariational.moveTransportChart_of_blockTransportChart`: the transports of a
  gauged move are defined.
* `CoreLean.RetainedVariational.gauge_mul_inv_eq_of_axialOnBlock`: two transformations of one
  configuration into the axial gauge differ on a block by a constant.
* `CoreLean.WilsonLoop.DomainSeq.exists_axialOnBlock_gaugedMove_and_norm_le`: the transformation of
  `def:gauged-move` makes the moved configuration axial on a block, and is close to `1` there.
* `CoreLean.WilsonLoop.LocalisedSetting.isAxialGauge_of_chainStep`: a field in the axial gauge of a
  sequence is in that of the localised sequence.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_norm_gauge_sub_one_le`: the bound for the base of
  `lem:collar-flow`.

## References

* Core, `def:axial-gauge`, `def:gauged-move`, `lem:gauged-bound`, `lem:collar-flow`,
  `prop:second-configuration`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge
  RelativeAverage PairConcrete RetainedInteriorParentChain BlockPaths LatticePaths AxialReference
  Logarithm RetainedGaugedBound

variable {N : ℕ} {S : SeqDom} {U W : Config N (SequenceAverages.N0 S)}
  {q : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {p : BPt S}

/-- **A function which is constant along the chains of a block is constant on it.** -/
theorem eq_centre_of_forall_parent {α : Type*} {f : Site (SequenceAverages.N0 S) → α}
    (h : ∀ j < p.val.1, ∀ x : Site (nn (hS S) S.mT S.k j), levelPoint S j x ∈ S.Δy p.val →
      f (SFCov.ups (hS S) S.mT S.k j x) = f (SFCov.ups (hS S) S.mT S.k (j + 1) (parent S j x)))
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Δy p.val) :
    f x = f (SFCov.ups (hS S) S.mT S.k p.val.1 (crd S p.val.1 p.val.2)) := by
  have key : ∀ m j, j + m = p.val.1 → ∀ x : Site (nn (hS S) S.mT S.k j),
      levelPoint S j x ∈ S.Δy p.val → f (SFCov.ups (hS S) S.mT S.k j x) =
        f (SFCov.ups (hS S) S.mT S.k p.val.1 (crd S p.val.1 p.val.2)) := by
    intro m
    induction m with
    | zero =>
      rintro j hj x hx
      obtain rfl : j = p.val.1 := hj
      obtain rfl := at_top_eq_centre S p x hx
      rfl
    | succ m ih =>
      intro j hj x hx
      exact (h j (by omega) x hx).trans
        (ih (j + 1) (by omega) _ (parent_mem_determining_block S p (by omega) x hx))
  exact key p.val.1 0 (Nat.zero_add _) x hx

/-- The mean transports from a site are defined for a transform, if they are defined, with half of
the radius, for the configuration and the transformation is at most doubling at the site. -/
theorem _root_.CoreLean.RelativeAverage.GoodAt.meanTransportChartAt_gauge {n : ℕ} [NeZero n]
    {V : Config N n} {z : Site n} {h : ℕ} (hV : GoodAt V z h)
    {g : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hg : ∀ X, ‖Ad (g z) X‖ ≤ 2 * ‖X‖) :
    MeanTransportChartAt (V.gauge g) z h := by
  refine (meanTransportChartAt_iff _ _ _).2 fun x i ↦ ⟨Ad (g z) (expsG V z h x i), ?_, ?_⟩
  · have h₀ : quotG V z h x i = expU (Complex.I • expsG V z h x i) := by
      ext1
      change (quotG V z h x i : Matrix (Fin N) (Fin N) ℂ) = (expU (Complex.I •
        ((1 / Complex.I : ℂ) • LogM (quotG V z h x i : Matrix (Fin N) (Fin N) ℂ))) : Matrix _ _ ℂ)
      rw [expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM (hV.1 x i)]
    rw [← Ad_smul, expU_Ad, ← h₀, quotG, quotG, holG_gauge, holG_gauge]
    group
  · exact (hg _).trans (by linarith [hV.expsG_le x i])

/-- **The transports of a gauged move are defined** (Core, `def:gauged-move`) on a block on which
those of the move are in their charts and the adjoint action of its transformation is at most
doubling. -/
theorem moveTransportChart_of_blockTransportChart {A : Form1 N (SequenceAverages.N0 S)}
    (hW : ∀ j < p.val.1, BlockTransportChart S .mean p j
      (averaged S (AverageHolo.moveC U (aC S • A)) j))
    (hg : ∀ x, S.ef x ∈ S.Δy p.val → ∀ X, ‖Ad (principalAdmissibleTransformation S .mean U
      (AverageHolo.moveC U (aC S • A)) x) X‖ ≤ 2 * ‖X‖) : MoveTransportChart S U A p := by
  intro j hj y hy
  have hV := hW j hj y hy
  refine ⟨fun x i ↦ ⟨hV.1 x i, (hV.expsG_le x i).trans (by norm_num)⟩, ?_⟩
  have he : averaged S (constraintChartMove S U A) j =
      (averaged S (AverageHolo.moveC U (aC S • A)) j).gauge
        (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A)) ∘
          SFCov.ups (hS S) S.mT S.k j) :=
    SFCov.Mpow_gauge _ _ _ _ _ j (hj.trans_le p.property.1).le
  rw [he]
  refine hV.meanTransportChartAt_gauge (hg _ ?_)
  change levelPoint S 0 (SFCov.ups (hS S) S.mT S.k (j + 1) y) ∈ _
  rwa [levelPoint_ups S (hj.trans_le p.property.1)]

/-- **Two transformations into the axial gauge differ by a constant** (Core, `def:axial-gauge`,
the uniqueness in `lem:axial-representative` block by block): if `U` and `W^q` are in the axial
gauge on a block, `q g⁻¹` is constant on it, `g` the transformation of `W` relative to `U`.

Upstream's `Axial.rep_unique` is the uniqueness for functions at the points of all levels which
satisfy the condition at all of these points and are given from the level of the block on.  Here the
condition holds on one block only and the value of `q` at its centre is free, so that the conclusion
is the equality up to a constant; and `q` has complex values, so that the covariance of the
transports needs the bound `hq`. -/
theorem gauge_mul_inv_eq_of_axialOnBlock (hU : AxialOnBlock S p U)
    (hW : ∀ j < p.val.1, BlockTransportChart S .mean p j (averaged S W j))
    (hq : ∀ x, S.ef x ∈ S.Δy p.val → ∀ X, ‖Ad (q x) X‖ ≤ 2 * ‖X‖)
    (hWq : AxialOnBlock S p (W.gauge q)) {x z : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ S.Δy p.val) (hz : S.ef z ∈ S.Δy p.val) :
    q x * (principalAdmissibleTransformation S .mean U W x)⁻¹ =
      q z * (principalAdmissibleTransformation S .mean U W z)⁻¹ := by
  have key := fun x hx ↦ eq_centre_of_forall_parent (p := p) (x := x)
    (f := fun z ↦ q z * (principalAdmissibleTransformation S .mean U W z)⁻¹) (fun j hj x hx ↦ by
      have h := (transportFromParent_gauge hq hj hx (hW j hj)).symm.trans (hWq j hj x hx)
      rw [principalAdmissibleTransformation_chain hU W hj x hx, ← mul_inv_eq_one.1 h]
      group) hx
  exact (key x hx).trans (key z hz).symm

/-- The axial gauge on a block reads the configuration on the bonds of the block only. -/
theorem axialOnBlock_congr (hU : AxialOnBlock S p U) (h : AgreesOnDeterminingBlock S p 0 U W) :
    AxialOnBlock S p W := fun j hj x hx ↦ by
  rw [← hU j hj x hx]
  exact (transportFromParent_congr_on_determining_block S .mean p (fun j hj ↦
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))) h hj x hx).symm

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

open Finset Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  RetainedAdmissiblePair PairConcrete LatticePaths AverageHolo RelativeAverage RetainedGaugedBound

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The bonds of the determining block of a point, on upstream's lattice: configurations which agree
on the bonds of the cell agree on the block. -/
theorem agreesOnDeterminingBlock_cast {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {p : BPt D.toSeqDom} {V W : Config N S.size}
    (h : EqOnBondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)) V W) :
    AgreesOnDeterminingBlock D.toSeqDom p 0 (V.cast D.size_eq_N0) (W.cast D.size_eq_N0) := by
  intro μ z hz hz'
  change D.toSeqDom.ef z ∈ _ at hz
  change D.toSeqDom.ef (z + unit _ μ) ∈ _ at hz'
  obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 z
  rw [← Site.cast_add_unit] at hz'
  rw [Config.cast_apply_cast, Config.cast_apply_cast]
  exact h (μ, z) (mem_bondsIn.2 ⟨(D.ef_mem_Δy_iff p).1 hz, (D.ef_mem_Δy_iff p).1 hz'⟩)

/-- **The transformation of a small move into the axial gauge, on a block** (Core,
`def:gauged-move`, `lem:gauged-bound`): there are `ρ > 0` and `K > 0`, depending on `G` and `L`
only, with the following property.  Let `Δ` be a block of the scale `a_j` of a sequence of domains,
of a point of the layer `j`, let `U` be a gauge field with `|U(∂p) - 1| ≤ ρ (a₀/a_j)²` at the
plaquettes in `Δ` and in the axial gauge there, and `A` a form with values in `𝔤^c` and
`a_j |A| ≤ t ≤ ρ` on the bonds of `Δ`.  Then `𝒢(A; U)` is in the axial gauge on `Δ`; and if
`(e^{ia₀A}U)^q` is, where the adjoint action of `q` is at most doubling, and `q` is `1` at one point
of `Δ`, then `‖q - 1‖ ≤ K t` and `‖q⁻¹ - 1‖ ≤ K t` on `Δ`. -/
theorem exists_axialOnBlock_gaugedMove_and_norm_le (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (U : GField G S.size) (A : Form1 N S.size) (t : ℝ),
      0 ≤ t → t ≤ ρ → ∀ p : BPt D.toSeqDom,
      (∀ q ∈ plaquettesIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)),
        (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2) →
      (∀ b ∈ bondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)),
        A b.1 b.2 ∈ G.lieC ∧ S.spacing p.val.1 * ‖A b.1 b.2‖ ≤ t) →
      AxialOnBlock D.toSeqDom p (U.toConfig.cast D.size_eq_N0) →
      AxialOnBlock D.toSeqDom p ((D.gaugedMove A U.toConfig).cast D.size_eq_N0) ∧
        ∀ q : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ z ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p), ∀ X, ‖Ad (q z) X‖ ≤ 2 * ‖X‖) →
          AxialOnBlock D.toSeqDom p
            (((moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)).gauge q).cast D.size_eq_N0) →
          ∀ z ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p), q z = 1 →
          ∀ x ∈ (S.cells p.val.1 p.2.1).sites (D.bptSite p),
            ‖(q x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * t ∧
              ‖(((q x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
                K * t := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨ρ₁, _, hρ₁, -, h₁⟩ := exists_move_of_move_chart G G.isClosed_mats ((L - 1) / 2) hL
    (r₀ := 1 / 4096) (by norm_num)
  obtain ⟨ρ₂, C, hρ₂, hC, h₂⟩ := exists_norm_moveGauge_sub_one_le G L
  refine ⟨min (min ρ₁ ρ₂) (1 / (8 * C)), 16 * C, by positivity, by positivity, ?_⟩
  intro S hS e he R _ D U A t ht htρ p hU hA hax
  subst hS
  simp only [le_min_iff] at htρ
  obtain ⟨⟨ht₁, ht₂⟩, ht₃⟩ := htρ
  have hCt : C * t ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at ht₃
    linarith
  set T := (S.cells p.val.1 p.2.1).sites (D.bptSite p) with hT
  set w := D.moveGauge A U.toConfig with hw
  have hU' (ρ' : ℝ) (hρ' : min (min ρ₁ ρ₂) (1 / (8 * C)) ≤ ρ') (q) (hq : q ∈ plaquettesIn T) :
      (plaqDev U q : ℝ) ≤ ρ' * (S.spacing 0 / S.spacing p.val.1) ^ 2 :=
    (hU q hq).trans (mul_le_mul_of_nonneg_right hρ' (sq_nonneg _))
  -- the transports of the move are in their charts
  have hchart := (admissiblePair_analyticChart_of_groupChart D.toSeqDom p _ _ (by norm_num) le_rfl
    (h₁ D.toSeqDom rfl p (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A) 0 ρ₁ ρ₁ 0
      (by rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _)
      hρ₁.le le_rfl hρ₁.le le_rfl le_rfl hρ₁.le
      (fun μ ν z _ ↦ hs_plaq_cast_le_of_forall_mem_plaquettesIn hρ₁.le
        (hU' ρ₁ ((min_le_left _ _).trans (min_le_left _ _))) μ ν z)
      (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn
        (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ ρ₁)
        fun b hb ↦ ⟨(hA b hb).1, (hA b hb).2.trans ht₁⟩)
      (fun μ z _ _ ↦ by simp)).1)
  have hW := fun j hj ↦ (hchart j hj).2.2.2.1
  -- the bound of the explicit transformation
  have hwn (x) (hx : x ∈ T) : ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * t :=
    h₂ rfl D U A ρ₂ t hρ₂.le le_rfl ht ht₂ p.val.1 p.2.1 (D.bptSite p) x hx
      (D.sc_eq_and_mem_sites_of_ef_mem_Δy p ((D.ef_mem_Δy_iff p).2 hx)).1
      (hU' ρ₂ ((min_le_left _ _).trans (min_le_right _ _))) hA
  have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := norm_one.le
  have hwAd (x) (hx : x ∈ T) (X) : ‖Ad (w x) X‖ ≤ 2 * ‖X‖ := by
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _)).trans ?_)
    nlinarith [Units.norm_mul_norm_inv_le_two h1 _ ((hwn x hx).trans (hCt.trans (by norm_num))),
      norm_nonneg X]
  have hsite {P : Site S.size → Prop} (h : ∀ x ∈ T, P x) (z) (hz : D.toSeqDom.ef z ∈
      D.toSeqDom.Δy p.val) : P (z.cast D.size_eq_N0.symm) :=
    h _ ((D.ef_mem_Δy_iff p).1 (by simpa using hz))
  constructor
  · refine axialOnBlock_gaugedMove
      (moveTransportChart_of_blockTransportChart hW fun z hz X ↦ ?_) hax
    have h := hsite (P := fun x ↦ ‖Ad (w x) X‖ ≤ 2 * ‖X‖) (fun x hx ↦ hwAd x hx X) z hz
    simpa only [hw, moveGauge, Site.cast_symm_cast] using h
  · intro q hq hWq z hz hqz x hx
    have key := gauge_mul_inv_eq_of_axialOnBlock hax hW
      (q := fun z ↦ q (z.cast D.size_eq_N0.symm))
      (fun z hz X ↦ hsite (P := fun x ↦ ‖Ad (q x) X‖ ≤ 2 * ‖X‖) (fun x hx ↦ hq x hx X) z hz)
      (by rw [moveC_cast_aC_smul, ← Config.cast_gauge]; exact hWq)
      ((D.ef_mem_Δy_iff p).2 hx) ((D.ef_mem_Δy_iff p).2 hz)
    simp only [Site.cast_cast, Site.cast_rfl] at key
    replace key : q x * (w x)⁻¹ = q z * (w z)⁻¹ := key
    rw [hqz, one_mul] at key
    have e₁ : q x = (w z)⁻¹ * w x := mul_inv_eq_iff_eq_mul.1 key
    have e₂ : (q x)⁻¹ = (w x)⁻¹ * w z := by rw [e₁, mul_inv_rev, inv_inv]
    have hCt' : C * t ≤ 1 / 2 := by linarith
    have bound (z x) (hz : z ∈ T) (hx : x ∈ T) :
        ‖(((w z)⁻¹ * w x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          16 * C * t := by
      have a₁ := Units.norm_inv_sub_one_le_two_mul (w z) (hwn z hz) hCt'
      have a₂ := norm_le_one_add_of_norm_sub_one_le h1 (hwn x hx)
      have e : (((w z)⁻¹ * w x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 =
          ((((w z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) * w x +
            ((w x : Matrix (Fin N) (Fin N) ℂ) - 1) := by
        rw [Units.val_mul]
        noncomm_ring
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
        (mul_le_mul a₁ a₂ (norm_nonneg _) (by positivity))) (hwn x hx)).trans ?_)
      nlinarith [mul_nonneg hC.le ht]
    exact ⟨e₁ ▸ bound z x hz hx, e₂ ▸ bound x z hx hz⟩

/-! ### Fields in the axial gauge of the mean rule -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {W : Finset (Site S.size)}

/-- **The field of a regular centre is in the axial gauge** (Core, `def:chain-pair`(ii): "their
minimal configuration `U^r` in the axial gauge"), on the blocks in the support. -/
theorem IsRegularCentre.axialOnBlock {a₀v a₁v B₃ : ℝ} {Z : MinimiserCentre G S}
    (h : D.IsRegularCentre hr hG W a₀v a₁v Z)
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.Ω 1 ⊆ W) (ha₀ : 0 ≤ a₀v)
    (ha : a₀v ≤ regAvgSmallConst G r S.L) {p : BPt D.toSeqDom}
    (hp : (S.cells p.val.1 p.2.1).sites (D.bptSite p) ⊆ W) :
    AxialOnBlock D.toSeqDom p (Z.field.toConfig.cast D.size_eq_N0) := by
  have hmin := H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) h.isRegularData
  have hax := H.isAxialGaugeOn_axialMinimiser (TransportRule.mean S hr hG) h.isRegularData
  rw [← h.restrict_field] at hmin hax
  have hch : D.MeanChains hr ((SupportField.restrict W Z.field).extend Z.data.background) :=
    meanChains_of_restrict_mem_regularFields hW ha₀ ha
      (by rw [SupportField.restrict_extend]; exact hmin.1.1)
  refine axialOnBlock_congr (hch.isAxialGauge_iff_axialOnBlock.1 hax p)
    (agreesOnDeterminingBlock_cast ?_)
  intro b hb
  rw [GField.toConfig_apply, SupportField.extend_of_mem _ _ (bondsIn_mono hp hb)]
  rfl

end CoreLean.WilsonLoop.DomainSeq

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks SmallFieldBlocks Lattices SeqDom SequenceIndex RetainedGauge
  RetainedVariational LatticePaths AverageHolo RelativeAverage RetainedGaugedBound PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The plaquettes of a reference field on the domains of the localised sequence. -/
theorem _root_.CoreLean.WilsonLoop.IsReferenceField.plaqDev_le {S : Scales} {e e' : ℕ}
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}
    {hG : G.LieInput} {t : ℝ} {U : SupportField G 𝔖.X} (h : IsReferenceField 𝔖 hG t U) (ht : 0 ≤ t)
    {i : ℕ} (hi : i ≤ S.k) {x : Site S.size} {μ κ : Fin 4}
    (hx : plaqCorners x μ κ ⊆ 𝔖.X ∩ 𝔖.D'.Ω i) :
    (plaqDev (U.extend 1) (x, μ, κ) : ℝ) ≤ t * (S.spacing 0 / S.spacing i) ^ 2 :=
  plaqDev_extend_le_of_mem_regularFields 𝔖.D hG ht h.mem_regularFields 1 hi
    (hx.trans (inter_subset_inter_left (𝔖.Ω_subset i)))

omit [NeZero N] [CompactSpace G.carrier] in
/-- A reference field has small plaquettes on the domains of the localised sequence, if the first of
these domains lies in `Y`. -/
theorem _root_.CoreLean.WilsonLoop.IsReferenceField.hasSmallPlaquettes {S : Scales} {e e' : ℕ}
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}
    {hG : G.LieInput} {t : ℝ} {U : SupportField G 𝔖.X} (h : IsReferenceField 𝔖 hG t U) (ht : 0 ≤ t)
    (hΩ : 𝔖.D'.Ω 1 ⊆ 𝔖.Y) {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ S.k) :
    𝔖.D'.HasSmallPlaquettes i (U.extend 1) t := fun _ _ _ hz ↦
  h.plaqDev_le ht hik
    (subset_inter (((hz.trans (𝔖.D'.Ω_anti hi)).trans hΩ).trans 𝔖.Y_subset_X) hz)

omit [NeZero N] in
/-- **A field in the axial gauge of the given sequence on `X` is in that of the localised sequence**
(Core, `def:chain-base`, `lem:collar-flow`), if the first domain of the latter lies in `Y`: its
domains are subsets, `Ω'_i ⊆ Ω_i`, so that its chains are parts of those of the given sequence. -/
theorem isAxialGauge_of_chainStep {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {R R' : ℕ} (𝔖 : LocalisedSetting he R he' R') {𝔱 : TransportRule G S} {hr : G.IsLogRadius r}
    {F : GField G S.size} (hΩ : 𝔖.D'.Ω 1 ⊆ 𝔖.Y)
    (hax : ∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x, 𝔱.chainStep hr F m x = 1) :
    𝔖.D'.IsAxialGauge 𝔱 hr F := (𝔖.D'.isAxialGauge_iff _ _).2 fun z m hm ↦ by
  have hz : z ∈ 𝔖.D'.Ω 1 := 𝔖.D'.Ω_anti (by omega : 1 ≤ 𝔖.D'.toDomSeq.sc z)
    (𝔖.D'.mem_toDomSeq_Ω.1 (𝔖.D'.toDomSeq.mem_sc z))
  refine hax z (𝔖.Y_subset_X (hΩ hz)) m (hm.trans_le ((𝔖.D.toDomSeq.mem_iff z _).1 ?_))
  exact 𝔖.D.mem_toDomSeq_Ω.2 (𝔖.Ω_subset _ (𝔖.D'.mem_toDomSeq_Ω.1 (𝔖.D'.toDomSeq.mem_sc z)))

/-- **The transformation of the base of `lem:collar-flow` is close to `1`** (Core, the proof of
`prop:second-configuration`; `lem:gauged-bound`): there are `c > 0` and `K > 0`, depending on `G`,
`r` and `L` only, such that for a reference field `U` with a constant `t ≤ c` which is in the axial
gauge of the given sequence, at a centre with a small polydisc and for a base `W₀ = e^{ia₀𝐒₀}U =
U_{Y'}(𝖵_{W₀})^{g₀}` with the constant `τ₀ ≤ c`, `‖g₀ - 1‖ ≤ K τ₀` and `‖g₀⁻¹ - 1‖ ≤ K τ₀` on `Y'`.

`U` is in the axial gauge of the localised sequence as well, `Ω'_i ⊆ Ω_i`, and so is
`U_{Y'}(𝖵_{W₀})`: on a block, `g₀⁻¹` is the transformation of the small move `W₀` of `U` into the
axial gauge which is `1` at the point of the determining set. -/
theorem exists_norm_gauge_sub_one_le (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R')
      (ν : FlowNumbers) (B₃ : ℝ),
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y → 0 ≤ ν.a₀v →
      ν.a₀v ≤ c → ∀ (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S) (t τ₀ : ℝ)
      (B : FlowBase N S), IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x,
        (TransportRule.mean S hr hG).chainStep hr (U.extend 1) m x = 1) →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c →
      𝔖.IsFlowBase hG ν U Z τ₀ B → τ₀ ≤ c → ∀ x ∈ 𝔖.Y,
        ‖(B.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * τ₀ ∧
          ‖(((B.gauge x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            K * τ₀ := by
  obtain ⟨ρ, K, hρ, hK, h⟩ := DomainSeq.exists_axialOnBlock_gaugedMove_and_norm_le G L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  refine ⟨min ρ (regAvgSmallConst G r L), K, lt_min hρ (regAvgSmallConst_pos G hr.pos hL), hK, ?_⟩
  intro S hS e e' he he' R R' _ 𝔖 ν B₃ H hW ha₀ ha U Z t τ₀ B hU ht htc hax hZ hB₆ hBρ hB hτ x hx
  subst hS
  rw [le_min_iff] at ha htc hBρ hτ
  have hΩ := hW.Ω_one_subset
  have hYX := 𝔖.Y_subset_X
  set p := determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0) with hp_def
  obtain ⟨hs, hxp⟩ := 𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p
    (mem_determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0))
  set T := (S.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p) with hT
  have hsc (z) (hz : z ∈ T) : 𝔖.D'.toDomSeq.sc z = p.val.1 :=
    (𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p ((𝔖.D'.ef_mem_Δy_iff p).2 hz)).1
  have hTΩ (z) (hz : z ∈ T) : z ∈ 𝔖.D'.Ω p.val.1 :=
    𝔖.D'.mem_toDomSeq_Ω.1 (hsc z hz ▸ 𝔖.D'.toDomSeq.mem_sc z)
  have hTY : T ⊆ 𝔖.Y := by
    have key : ∀ i (hi : i ≤ S.k), i = p.val.1 →
        (S.cells i hi).sites ((S.cells i hi).cubeOf x) = T := by
      rintro i hi rfl
      rw [CubeGrid.mem_sites.1 hxp]
    exact (key _ (𝔖.D'.toDomSeq.sc_le x) hs).symm.subset.trans
      (DomainSeq.isBlockUnion_of_Ω_one_subset hΩ x hx)
  -- the point of the determining set
  have hbc : bc 𝔖.D'.toDomSeq x ∈ T := by
    rw [bc, 𝔖.D'.toDomSeq_L, hs, ← S.centre_cubeOf_cells _ p.2.1, CubeGrid.mem_sites.1 hxp]
    exact CubeGrid.mem_sites.2 (CubeGrid.cubeOf_centre _)
  -- the bounds on the block
  have hUp (q) (hq : q ∈ plaquettesIn T) :
      (plaqDev (U.extend 1) q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2 := by
    have hq' := (mem_plaquettesIn.1 hq).2
    refine (hU.plaqDev_le ht p.2.1 (hq'.trans fun z hz ↦ mem_inter.2
      ⟨hYX (hTY hz), ?_⟩)).trans (mul_le_mul_of_nonneg_right htc.1 (sq_nonneg _))
    exact hTΩ z hz
  have hZp := hW.plaqDev_le_of_mem_regularFields ha₀ (hZ.restrict_field ▸
    (H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) hZ.isRegularData).1.1) p.2.1 hxp hs
  -- the reference field is in the axial gauge of the localised sequence
  have hUax : AxialOnBlock 𝔖.D'.toSeqDom p ((U.extend 1).toConfig.cast 𝔖.D'.size_eq_N0) := by
    have hch : 𝔖.D'.MeanChains hr (U.extend 1) := DomainSeq.meanChains_of_plaqDev_le ht htc.2
      fun i hi hik ↦ hU.hasSmallPlaquettes ht hΩ hi hik
    exact (hch.isAxialGauge_iff_axialOnBlock (hG := hG)).1 (𝔖.isAxialGauge_of_chainStep hΩ hax) p
  -- the minimiser at the data of the base is in the axial gauge
  have hdef := hB.isDefined
  have hMax := (h rfl 𝔖.D' Z.field _ _ (mul_nonneg hB₆ ((norm_nonneg _).trans
    hdef.layerRows_mem.2)) hBρ.1 p (fun q hq ↦ (hZp q hq).trans (by gcongr; exact ha.1))
    (fun b hb ↦ ⟨hdef.isSupportBackgroundBase.complexAxialForm_mem_lieC hdef.layerRows_mem _ _,
      hdef.isSupportBackgroundBase.mul_norm_complexAxialForm_le hdef.layerRows_mem
        (mul_le_mul_of_nonneg_left hdef.layerRows_mem.2 hB₆)
        (𝔖.D'.spacing_le_vectorBlockSpacing p.2.1
          (by simpa using hTΩ _ (mem_bondsIn.1 hb).1)) _⟩)
    (hZ.toIsRegularCentre.axialOnBlock H hΩ ha₀ ha.2 hTY)).1
  -- the base is a small move of the reference field
  have hS := hB.isBaseRep
  have hτ₀ : 0 ≤ τ₀ := (unitNorm_nonneg (S.spacing_pos _).le).trans (hS.unitNorm_le x hx)
  have key := (h rfl 𝔖.D' (U.extend 1) B.form τ₀ hτ₀ hτ.1 p hUp (fun b hb ↦ ?_) hUax).2
    (fun z ↦ (B.gauge z)⁻¹) (fun z hz X ↦ (hB.norm_Ad_le z (hTY hz) X).2)
    (axialOnBlock_congr hMax (DomainSeq.agreesOnDeterminingBlock_cast fun b hb ↦ ?_)) _ hbc
    (by rw [hB.gauge_bc x hx, _root_.inv_one]) x hxp
  · rw [inv_inv] at key
    exact key.symm
  · have hbY := hTY (mem_bondsIn.1 hb).1
    refine ⟨hS.form_mem b (bondsIn_mono (hTY.trans hYX) hb), le_trans ?_
      (hS.unitNorm_le b.2 hbY)⟩
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (mul_norm_le_unitNorm (S.spacing_pos _).le b.1)
    rw [← hsc _ (mem_bondsIn.1 hb).1]
    exact 𝔖.spacingAt_le _
  · have h₁ := hS.eq b (bondsIn_mono (hTY.trans hYX) hb)
    have h₂ := hB.eq_gauge b (bondsIn_mono hTY hb)
    have h₃ : moveC (U.extend 1).toConfig (((S.spacing 0 : ℝ) : ℂ) • B.form) b.1 b.2 =
        B.config b.1 b.2 := by
      rw [h₁]
      simp only [expMul, moveC, Pi.smul_apply, smul_smul]
    rw [Config.gauge, h₃, h₂]
    change 𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages B.config) b.1 b.2 = _
    simp only [Config.gauge]
    group

end CoreLean.WilsonLoop.LocalisedSetting
