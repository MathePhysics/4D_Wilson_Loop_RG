module

public import CoreLean.WilsonLoop.Core.GaugedMove
public import CoreLean.WilsonLoop.Core.MoveGaugeBound

/-!
# The gauged move of a transform

`lem:gauged-covariance` (Core): the gauged move of the transform `W^k` by the transformed form
`Ad_k H` is a transform of the gauged move of `W` by `H`.

Upstream has the covariance for unitary transformations and the logarithm of the series
(`RetainedAdmissiblePair.admissibleTransformation_unitary_gauge_of_chart`).  The chain uses it at
complex transformations: at complex pairs the transformation `k₃` of the first configuration has
values in the complexified group.  Here it is for a transformation `k` whose adjoint action is at
most doubling on the block, and for the principal logarithm, of which `gaugedMove` is made.

## Main statements

* `CoreLean.RetainedVariational.principalAdmissibleTransformation_gauge`: the gauge transformation
  of a move is covariant, on a block on which the transports are in their charts.
* `CoreLean.WilsonLoop.DomainSeq.gaugedMove_gauge`: **`lem:gauged-covariance`** for every
  configuration and every form at which the transports are defined
  (`CoreLean.WilsonLoop.DomainSeq.MoveChartAt`).
* `CoreLean.WilsonLoop.DomainSeq.exists_moveChartAt`, `exists_gaugedMove_gauge`: the transports are
  defined for small moves of regular fields, and the lemma for these.

## Implementation notes

The Core's right side is the transform by `k̄`, the function `k(y)` on the block of `y`.  Here it is
the transform by `k`: the normalisation of `gaugedMove` gives the result the transports of the base,
and those of `W^k` are the transforms by `k` of those of `W` (see the notes of
`CoreLean.WilsonLoop.Core.GaugedMove`).  The two agree at the points of the determining set, which
are the points at which the averages of the chain read the transformation.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:gauged-covariance`, `eq:gauged-covariance`,
  `def:gauged-move`, `eq:site-factors`, `lem:admissible-explicit`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge
  RelativeAverage PairConcrete RetainedInteriorParentChain BlockPaths LatticePaths AxialReference
  Logarithm

variable {N : ℕ} {S : SeqDom}

/-- **The mean of the logarithms is covariant under a conjugation**, for a logarithm which is.
Upstream has it for the logarithm of the series (`expMeanLog_conj`, private). -/
theorem expMeanLogWith_conj
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
    {g : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hlog : ∀ T, log (g * T * g⁻¹) = Ad g (log T))
    (T : Pts (hS S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    expMeanLogWith S log (fun q ↦ g * T q * g⁻¹) = g * expMeanLogWith S log T * g⁻¹ := by
  unfold expMeanLogWith
  rw [Finset.sum_congr rfl fun q _ ↦ hlog (T q), ← Ad_sum, ← Ad_smul, expU_Ad]

variable {U W : Config N (SequenceAverages.N0 S)}
  {k : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {p : BPt S}

/-- **The mean transports of a transform**, for a transformation `q` at most doubling at the first
end. -/
theorem trans_gauge_of_goodAt {n : ℕ} [NeZero n] {V : Config N n} {z : Site n} {h : ℕ}
    (hV : GoodAt V z h) {q : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hq : ∀ X, ‖Ad (q z) X‖ ≤ 2 * ‖X‖) (x : Pts h) :
    trans (V.gauge q) z h x = q z * trans V z h x * (q (ofs z (offP h x)))⁻¹ :=
  trans_gauge _ _ _ _ _ hq (hV.expsG_le x)

/-- The transports of the averages of a transform, at the points of a block. -/
theorem trans_averaged_gauge (hk : ∀ x, S.ef x ∈ S.Δy p.val → ∀ X, ‖Ad (k x) X‖ ≤ 2 * ‖X‖) {j : ℕ}
    (hj : j < p.val.1) {y : Site (nn (hS S) S.mT S.k (j + 1))}
    (hy : levelPoint S (j + 1) y ∈ S.Δy p.val)
    (hU : BlockTransportChart S .mean p j (averaged S U j)) (x : Pts (hS S)) :
    trans (averaged S (U.gauge k) j) (up (hS S) S.mT S.k j y) (hS S) x =
      k (SFCov.ups (hS S) S.mT S.k j (up (hS S) S.mT S.k j y)) *
          trans (averaged S U j) (up (hS S) S.mT S.k j y) (hS S) x *
        (k (SFCov.ups (hS S) S.mT S.k j
          (ofs (up (hS S) S.mT S.k j y) (offP (hS S) x))))⁻¹ := by
  have hjk := hj.trans_le p.property.1
  have he : averaged S (U.gauge k) j =
      (averaged S U j).gauge (k ∘ SFCov.ups (hS S) S.mT S.k j) :=
    SFCov.Mpow_gauge _ _ _ _ _ j hjk.le
  rw [he]
  refine trans_gauge_of_goodAt (hU y hy) (q := k ∘ SFCov.ups (hS S) S.mT S.k j) (hk _ ?_) x
  change levelPoint S 0 (SFCov.ups (hS S) S.mT S.k (j + 1) y) ∈ _
  rwa [levelPoint_ups S hjk]

/-- **The transports along the chains of a transform**: `M^n(U^k)(x_{n+1}, x_n) =
k(x_{n+1}) M^n(U)(x_{n+1}, x_n) k(x_n)⁻¹` along the chains of a block. -/
theorem transportFromParent_gauge (hk : ∀ x, S.ef x ∈ S.Δy p.val → ∀ X, ‖Ad (k x) X‖ ≤ 2 * ‖X‖)
    {j : ℕ} (hj : j < p.val.1) {y : Site (nn (hS S) S.mT S.k j)}
    (hy : levelPoint S j y ∈ S.Δy p.val)
    (hU : BlockTransportChart S .mean p j (averaged S U j)) :
    transportFromParent S .mean (U.gauge k) j y =
      k (SFCov.ups (hS S) S.mT S.k (j + 1) (parent S j y)) * transportFromParent S .mean U j y *
        (k (SFCov.ups (hS S) S.mT S.k j y))⁻¹ := by
  have he := trans_averaged_gauge (U := U) hk hj (parent_mem_determining_block S p hj y hy) hU
    (parentCoordinate S j y)
  rw [← parentCoordinate_eq_ofs S (hj.trans_le p.property.1) y] at he
  exact he

variable [NeZero N]

/-- The transports of the normalised averages formed with the principal logarithm are in the chart
where those formed with the logarithm of the series are. -/
theorem blockTransportChart_principalAdmissibleFactorData
    (h : AdmissibleTransformationAnalyticChart S .mean U W p) {j : ℕ} (hj : j < p.val.1) :
    BlockTransportChart S .mean p j (principalAdmissibleFactorData S .mean U W j).1 := by
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  have hF := (principalAdmissibleFactorData_agree hSize
    (fun i hi y hy x ↦ (h i hi).2.2.2.2.2.2 y hy x) j hj.le).2
  exact fun y hy ↦ (goodAt_local (hSize j hj) fun μ z hz hz' ↦
    hF μ z (bm_mem_determining_block S p hj y hy z hz)
      (bm_mem_determining_block S p hj y hy _ hz')).2 ((h j hj).2.2.2.2.2.1 y hy)

/-- **The site factors are covariant** (Core, `lem:gauged-covariance`, "the covariance of the site
factors"): `v_j(W^k)(y) = k(y) v_j(W)(y) k(y)⁻¹` at the points of a block. -/
theorem principalAdmissibleFactorData_gauge
    (h : AdmissibleTransformationAnalyticChart S .mean U W p)
    (hk : ∀ x, S.ef x ∈ S.Δy p.val → ∀ X, ‖Ad (k x) X‖ ≤ 2 * ‖X‖) :
    ∀ j ≤ p.val.1, ∀ y : Site (nn (hS S) S.mT S.k j), levelPoint S j y ∈ S.Δy p.val →
      (principalAdmissibleFactorData S .mean (U.gauge k) (W.gauge k) j).2 y =
        k (SFCov.ups (hS S) S.mT S.k j y) * (principalAdmissibleFactorData S .mean U W j).2 y *
          (k (SFCov.ups (hS S) S.mT S.k j y))⁻¹ := by
  intro j
  induction j with
  | zero =>
    intro _ y _
    change 1 = _ * 1 * _⁻¹
    rw [mul_one, mul_inv_cancel]
  | succ j ih =>
    intro hj y hy
    have hjk := hj.trans p.property.1
    set z := up (hS S) S.mT S.k j y with hz
    set F := principalAdmissibleFactorData S .mean U W j with hF
    set F' := principalAdmissibleFactorData S .mean (U.gauge k) (W.gauge k) j with hF'
    set w := k ∘ SFCov.ups (hS S) S.mT S.k j with hw
    have hzp : levelPoint S j z ∈ S.Δy p.val := by rwa [hz, levelPoint_up S hjk]
    -- the normalised averages of the transform are a transform of the normalised averages
    have hG : F'.1 = F.1.gauge fun x ↦ (F'.2 x)⁻¹ * (w x * F.2 x) := by
      have h₁ : (F.1.gauge F.2).gauge w = F'.1.gauge F'.2 := by
        rw [← averaged_eq_gauge_factorDataWith S .mean _ U W j (Nat.le_of_succ_le hjk),
          ← averaged_eq_gauge_factorDataWith S .mean _ (U.gauge k) (W.gauge k) j
            (Nat.le_of_succ_le hjk)]
        exact (SFCov.Mpow_gauge _ _ _ W k j (Nat.le_of_succ_le hjk)).symm
      funext μ x
      have h₂ := congrFun₂ h₁ μ x
      simp only [Config.gauge] at h₂ ⊢
      rw [← mul_right_inj (F'.2 x), ← mul_left_inj (F'.2 (x + unit _ μ))⁻¹, ← h₂]
      group
    have hq (x) (hx : levelPoint S j x ∈ S.Δy p.val) : (F'.2 x)⁻¹ * (w x * F.2 x) = w x := by
      rw [ih (Nat.le_of_succ_le hj) x hx]
      change (w x * F.2 x * (w x)⁻¹)⁻¹ * _ = _
      group
    have hT (x : Pts (hS S)) : trans F'.1 z (hS S) x =
        w z * trans F.1 z (hS S) x * (w (ofs z (offP (hS S) x)))⁻¹ := by
      have hkz : ∀ X, ‖Ad (w z) X‖ ≤ 2 * ‖X‖ := hk _ (by
        change levelPoint S 0 (SFCov.ups (hS S) S.mT S.k j z) ∈ _
        rwa [levelPoint_ups S (Nat.le_of_succ_le hjk)])
      rw [hG, trans_gauge_of_goodAt (blockTransportChart_principalAdmissibleFactorData h hj y hy)
        (by rw [hq z hzp]; exact hkz), hq z hzp, hq _
          (RetainedAxialRepresentative.child_in_determining_block S p hj y hy x)]
    have hT₀ (x : Pts (hS S)) := trans_averaged_gauge (U := U) hk hj hy (h j hj).2.2.2.1 x
    have alg (a b c d : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        a * b * d⁻¹ * (a * c * d⁻¹)⁻¹ = a * (b * c⁻¹) * a⁻¹ := by group
    have hstep : principalAdmissibleStepFactor S .mean (U.gauge k) j F'.1 y =
        w z * principalAdmissibleStepFactor S .mean U j F.1 y * (w z)⁻¹ := by
      unfold principalAdmissibleStepFactor admissibleStepFactorWith
      refine Eq.trans ?_ (expMeanLogWith_conj (fun T ↦ principalLog_Ad (w z) _) _)
      refine congrArg (expMeanLogWith S _) (funext fun x ↦ ?_)
      refine (congrArg₂ (fun a b ↦ a * b⁻¹) (hT x) (hT₀ x)).trans ?_
      exact alg (w z) _ _ _
    have hsucc (U W : Config N (SequenceAverages.N0 S)) :
        (principalAdmissibleFactorData S .mean U W (j + 1)).2 y =
          (principalAdmissibleFactorData S .mean U W j).2 z *
            principalAdmissibleStepFactor S .mean U j
              (principalAdmissibleFactorData S .mean U W j).1 y := rfl
    rw [hsucc, hsucc, ← hF, ← hF', hstep, ih (Nat.le_of_succ_le hj) z hzp]
    change w z * F.2 z * (w z)⁻¹ * _ = w z * _ * (w z)⁻¹
    group

/-- **The gauge transformation of a move is covariant** (Core, `lem:gauged-covariance`): if the
transports of `U` and `W` are in their charts on the block of a point of the determining set, and
the adjoint action of `k` is at most doubling there, then the transformation of `W^k` relative to
`U^k` is `k(x) g(x) k(x)⁻¹` on the block, `g` the transformation of `W` relative to `U`. -/
theorem principalAdmissibleTransformation_gauge
    (h : AdmissibleTransformationAnalyticChart S .mean U W p)
    (hk : ∀ x, S.ef x ∈ S.Δy p.val → ∀ X, ‖Ad (k x) X‖ ≤ 2 * ‖X‖)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Δy p.val) :
    principalAdmissibleTransformation S .mean (U.gauge k) (W.gauge k) x =
      k x * principalAdmissibleTransformation S .mean U W x * (k x)⁻¹ := by
  set w : ∀ j, Site (nn (hS S) S.mT S.k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    fun j z ↦ k (SFCov.ups (hS S) S.mT S.k j z)
  have hf := principalAdmissibleFactorData_gauge h hk p.val.1 le_rfl
    (crd S p.val.1 p.val.2) (determining_centre_mem S p)
  unfold principalAdmissibleTransformation admissibleTransformationWith
  rw [determiningBlockOfFine_eq S x p hx]
  refine Eq.trans ?_ (Axial.rep_conj (j := p.val.1) (p := parent S)
    (top := fun _ _ ↦ ((principalAdmissibleFactorData S .mean U W p.val.1).2
      (crd S p.val.1 p.val.2))⁻¹)
    (a := transportFromParent S .mean U) (b := transportFromParent S .mean W) w 0 x)
  unfold admissibleBlockRepresentativeWith
  refine Axial.rep_local _ _ _ _ _ _ _ _
    (fun j ↦ {z | j ≤ p.val.1 ∧ levelPoint S j z ∈ S.Δy p.val})
    (fun _ hj z hz ↦ ⟨Nat.succ_le_of_lt hj, parent_mem_determining_block S p hj z hz.2⟩)
    (fun j hj z hz ↦ ⟨transportFromParent_gauge hk hj hz.2 (h j hj).2.2.2.1,
      transportFromParent_gauge hk hj hz.2 (h j hj).2.2.2.2.1⟩)
    (fun j hj z hz ↦ ?_) 0 x ⟨Nat.zero_le _, hx⟩
  obtain rfl : j = p.val.1 := le_antisymm hz.1 hj
  obtain rfl := at_top_eq_centre S p z hz.2
  refine (congrArg Inv.inv hf).trans ?_
  change _ = k _ * _ * (k _)⁻¹
  group

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop

open AverageHolo in
/-- The configuration `e^{iaA}` at a bond. -/
theorem moveC_one_smul_apply {N m : ℕ} (a : ℂ) (A : Form1 N m) (μ : Fin 4) (x : Site m) :
    moveC 1 (a • A) μ x = expU ((Complex.I * a) • A μ x) := by
  rw [moveC, Pi.one_apply, Pi.one_apply, mul_one, Pi.smul_apply, Pi.smul_apply, smul_smul]

end CoreLean.WilsonLoop

namespace CoreLean.WilsonLoop.DomainSeq

open Finset Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  RetainedAdmissiblePair PairConcrete LatticePaths AverageHolo RelativeAverage

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `e^{ia Ad_k H} V^k = (e^{iaH} V)^k` (Core, `lem:gauged-covariance`, the first step). -/
theorem moveC_gauge_smul_adF1 {n : ℕ} [NeZero n] (V : Config N n)
    (k : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (a : ℂ) (H : Form1 N n) : moveC (V.gauge k) (a • AdF1 k H) = (moveC V (a • H)).gauge k := by
  have h : a • AdF1 k H = AdF k (a • H) := funext₂ fun _ _ ↦ (Ad_smul _ _ _).symm
  rw [h]
  exact moveC_gauge V k (a • H)

omit [NeZero N] in
/-- The move by a form of a configuration, on upstream's lattice of a sequence of domains. -/
theorem moveC_cast_aC_smul {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (V : Config N S.size) (B : Form1 N S.size) :
    moveC (V.cast D.size_eq_N0) (aC D.toSeqDom • Form1.cast D.size_eq_N0 B) =
      (moveC V (((S.spacing 0 : ℝ) : ℂ) • B)).cast D.size_eq_N0 := by
  rw [moveC_cast, aC, D.a0_toSeqDom]
  exact congrArg _ (map_smul (Form1.castₗ (N := N) D.size_eq_N0) _ B).symm

/-- **The transports which enter the gauged move `𝒢(H; W)` at a site are defined** (Core,
`def:gauged-move`): on the block of the determining set which contains `x`, the averages of `W`, of
`e^{ia₀H}W` and of its normalisations, and their transports, are in their charts. -/
def MoveChartAt {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
    (H : Form1 N S.size) (W : Config N S.size) (x : Site S.size) : Prop :=
  AdmissibleTransformationAnalyticChart D.toSeqDom .mean (W.cast D.size_eq_N0)
    ((moveC W (((S.spacing 0 : ℝ) : ℂ) • H)).cast D.size_eq_N0)
      (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0))

section Covariance

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {H : Form1 N S.size} {W : Config N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The gauge transformation of the gauged move is covariant** (Core, `lem:gauged-covariance`),
for every configuration `W` and every form `H` for which the transports are defined: if the adjoint
action of `k` is at most doubling on the block of `x`, the transformation of `𝒢(Ad_k H; W^k)` is
`k(x) g(x) k(x)⁻¹` at `x`, `g` that of `𝒢(H; W)`. -/
theorem MoveChartAt.moveGauge_gauge {x : Site S.size} (h : D.MoveChartAt H W x)
    (hk : ∀ z ∈ (S.cells _ (D.toDomSeq.sc_le x)).sites ((S.cells _ (D.toDomSeq.sc_le x)).cubeOf x),
      ∀ X, ‖Ad (k z) X‖ ≤ 2 * ‖X‖) :
    D.moveGauge (AdF1 k H) (W.gauge k) x = k x * D.moveGauge H W x * (k x)⁻¹ := by
  have hxp := mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
  rw [MoveChartAt] at h
  generalize determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) = p at h hxp
  obtain ⟨hs, hxp'⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hxp
  have key := principalAdmissibleTransformation_gauge (k := fun z ↦ k (z.cast D.size_eq_N0.symm)) h
    (fun z hz ↦ hk _ ?_) hxp
  · simp only [← Config.cast_gauge] at key
    simp only [moveGauge, moveC_cast_aC_smul, moveC_gauge_smul_adF1]
    simpa only [Site.cast_symm_cast] using key
  · have hz' := (D.ef_mem_Δy_iff p).1 (by simpa using hz :
      D.toSeqDom.ef ((z.cast D.size_eq_N0.symm).cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val)
    have hcell {i j : ℕ} (hij : i = j) (hi : i ≤ S.k) (hj : j ≤ S.k) {u w : Site S.size}
        (hu : u ∈ (S.cells i hi).sites ((S.cells i hi).cubeOf w)) :
        u ∈ (S.cells j hj).sites ((S.cells j hj).cubeOf w) := by
      subst hij
      exact hu
    exact hcell hs.symm p.2.1 (D.toDomSeq.sc_le x) ((CubeGrid.mem_sites.1 hxp').symm ▸ hz')

/-- **The gauged move of a transform** (Core, `lem:gauged-covariance`), for every configuration `W`
and every form `H` for which the transports are defined at the sites of `Y`, and a transformation
`k` whose adjoint action is at most doubling on the blocks of these sites:
`𝒢(Ad_k H; W^k) = 𝒢(H; W)^k` on the bonds of `Y`. -/
theorem gaugedMove_gauge {Y : Finset (Site S.size)} (h : ∀ x ∈ Y, D.MoveChartAt H W x)
    (hk : ∀ x ∈ Y,
      ∀ z ∈ (S.cells _ (D.toDomSeq.sc_le x)).sites ((S.cells _ (D.toDomSeq.sc_le x)).cubeOf x),
        ∀ X, ‖Ad (k z) X‖ ≤ 2 * ‖X‖) :
    EqOnBondsIn Y (D.gaugedMove (AdF1 k H) (W.gauge k)) ((D.gaugedMove H W).gauge k) := by
  intro b hb
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  rw [gaugedMove_eq_gauge, gaugedMove_eq_gauge, Config.gauge, (h _ h₁).moveGauge_gauge (hk _ h₁),
    (h _ h₂).moveGauge_gauge (hk _ h₂)]
  simp only [Config.gauge]
  rw [moveC_gauge_smul_adF1, Config.gauge]
  group

end Covariance

/-- **The transports are defined for small moves of regular fields** (Core, `def:gauged-move`,
`lem:admissible-explicit`): there is `ρ > 0`, depending on `G` and `L` only, with the following
property.  Let `x` be a site and `Δ` its block, of the scale `a_j`.  Let `U` be a gauge field with
`|U(∂p) - 1| ≤ ρ (a₀/a_j)²` at the plaquettes in `Δ`, `A` a form with values in `𝔤^c` and
`a_j |A| ≤ ρ` on the bonds of `Δ`, and `H` a form with `a_j |H| ≤ ρ` there.  Then the transports of
`𝒢(H; e^{ia₀A}U)` at `x` are defined. -/
theorem exists_moveChartAt (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (U : GField G S.size) (A H : Form1 N S.size)
      (j : ℕ) (hj : j ≤ S.k) (y : (S.cells j hj).Idx),
      ∀ x ∈ (S.cells j hj).sites y, D.toDomSeq.sc x = j →
      (∀ q ∈ plaquettesIn ((S.cells j hj).sites y),
        (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ b ∈ bondsIn ((S.cells j hj).sites y),
        A b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖A b.1 b.2‖ ≤ ρ) →
      (∀ b ∈ bondsIn ((S.cells j hj).sites y), S.spacing j * ‖H b.1 b.2‖ ≤ ρ) →
      D.MoveChartAt H (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)) x := by
  by_cases hL : 1 ≤ (L - 1) / 2
  · obtain ⟨ρ, C, hρ, -, h⟩ := exists_move_of_move_chart G G.isClosed_mats ((L - 1) / 2) hL
      (r₀ := 1 / 4096) (by norm_num)
    refine ⟨ρ, hρ, ?_⟩
    intro S hS e he R _ D U A H j hj y x hx hxj hU hA hH
    subst hS
    set p := determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) with hp_def
    have hxp := mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
    obtain ⟨hs, hxp'⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hxp
    obtain rfl : p.val.1 = j := hs.symm.trans hxj
    obtain rfl : D.bptSite p = y :=
      (CubeGrid.mem_sites.1 hxp').symm.trans (CubeGrid.mem_sites.1 hx)
    have hchart := (h D.toSeqDom rfl p (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A)
      (Form1.cast D.size_eq_N0 H) ρ ρ ρ
      (by rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _)
      hρ.le le_rfl hρ.le le_rfl hρ.le le_rfl
      (fun μ ν z _ ↦ hs_plaq_cast_le_of_forall_mem_plaquettesIn hρ.le hU μ ν z)
      (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn
        (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ ρ) hA)
      (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn
        (P := fun X ↦ S.spacing p.val.1 * ‖X‖ ≤ ρ) hH)).1
    have key := admissiblePair_analyticChart_of_groupChart D.toSeqDom p _ _ (by norm_num) le_rfl
      hchart
    simpa only [MoveChartAt, moveC_cast_aC_smul] using key
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩

/-- **`lem:gauged-covariance`** (Core) for small moves of regular fields: on a union `Y` of blocks
on which the hypotheses of `exists_moveChartAt` hold, `𝒢(Ad_k H; V^k) = 𝒢(H; V)^k` for
`V = e^{ia₀A}U`. -/
theorem exists_gaugedMove_gauge (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (U : GField G S.size) (A H : Form1 N S.size)
      (k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Y : Finset (Site S.size)),
      (∀ (j : ℕ) (hj : j ≤ S.k) (y : (S.cells j hj).Idx),
        ∀ x ∈ (S.cells j hj).sites y, x ∈ Y → D.toDomSeq.sc x = j →
        (∀ q ∈ plaquettesIn ((S.cells j hj).sites y),
          (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing j) ^ 2) ∧
        (∀ b ∈ bondsIn ((S.cells j hj).sites y),
          A b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖A b.1 b.2‖ ≤ ρ) ∧
        (∀ b ∈ bondsIn ((S.cells j hj).sites y), S.spacing j * ‖H b.1 b.2‖ ≤ ρ) ∧
        ∀ z ∈ (S.cells j hj).sites y, ∀ X, ‖Ad (k z) X‖ ≤ 2 * ‖X‖) →
      EqOnBondsIn Y (D.gaugedMove (AdF1 k H)
          ((moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)).gauge k))
        ((D.gaugedMove H (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A))).gauge k) := by
  obtain ⟨ρ, hρ, h⟩ := exists_moveChartAt G L
  refine ⟨ρ, hρ, fun {S} hS {e he R} _ D U A H k Y hY ↦ ?_⟩
  have hY' (x) (hx : x ∈ Y) := hY _ (D.toDomSeq.sc_le x) _ x (CubeGrid.mem_sites.2 rfl) hx rfl
  exact gaugedMove_gauge (fun x hx ↦ h hS D U A H _ _ _ x (CubeGrid.mem_sites.2 rfl) rfl
    (hY' x hx).1 (hY' x hx).2.1 (hY' x hx).2.2.1) fun x hx ↦ (hY' x hx).2.2.2

end CoreLean.WilsonLoop.DomainSeq
