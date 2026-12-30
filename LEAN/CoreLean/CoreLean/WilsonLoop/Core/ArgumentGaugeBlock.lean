module

public import CoreLean.CubeInv4
public import CoreLean.CubeDerivedAxial
public import CoreLean.LP4o
public import CoreLean.P3B2
public import CoreLean.RetainedAdmissiblePrincipalHolomorphy
public import CoreLean.WilsonLoop.Core.AxialTransformUnique
public import CoreLean.WilsonLoop.Core.MoveGaugeBound
public import CoreLean.WilsonLoop.Core.BoundaryMove
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units

/-!
# The gauge of the argument on a determining block

Core, `lem:argument-gauge`. The normalised transformation is the chain transport
of the argument. Comparison inside a block uses the transformation of the
relative move, whose base is the argument itself.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField RetainedVariational
  RetainedGauge RetainedGaugedBound RetainedAxialRepresentative RelativeAverage
  RetainedInteriorParentChain MultiscaleAverages BlockPaths LatticePaths AxialReference
  LatticeKappa PairConcrete AverageHolo

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
  {U W : Config N (SequenceAverages.N0 S)}
  {k u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The third configuration in the gauge of the argument (Core, `eq:argument-configuration`). -/
def argumentGauge (S : SeqDom) (U V : Config N (SequenceAverages.N0 S)) :=
  V.gauge (blockChainTransport S U)⁻¹

/-- At an axial argument the gauge of the third configuration is unchanged. -/
theorem argumentGauge_of_axial (hU : IsAxialGauge S U) :
    argumentGauge S U W = W := by
  have e : blockChainTransport S U = 1 := funext (blockChainTransport_one_of_axial S hU)
  rw [argumentGauge, e, _root_.inv_one, Config.gauge_one]

/-- Covariance on a bond in the common charts of the two arguments
(Core, `lem:argument-gauge`(iv)). -/
theorem argumentGauge_covariant {V V' : Config N (SequenceAverages.N0 S)}
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hc : V' μ x = V.gauge (blockConst S k) μ x)
    (h : ∀ y, y = x ∨ y = x + unit _ μ →
      BlockCharts S (determiningBlockOfFine S y) U ∧
      BlockCharts S (determiningBlockOfFine S y) (U.gauge k)) :
    argumentGauge S (U.gauge k) V' μ x = (argumentGauge S U V).gauge k μ x := by
  have e y hy := blockChainTransport_gauge_C S U k y (h y hy).1 (h y hy).2
  unfold argumentGauge
  rw [Config.gauge_gauge, Config.gauge, hc, Config.gauge, Config.gauge]
  simp only [Pi.inv_apply, Pi.mul_apply, e x (Or.inl rfl), e _ (Or.inr rfl)]
  group

/-- The recursion on a block, without a prescribed value at the centre. -/
def FollowsParents (S : SeqDom) (p : BPt S) (W : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop :=
  ∀ j < p.val.1, ∀ x : Site (nn (hS S) S.mT S.k j), levelPoint S j x ∈ S.Δy p.val →
    u (SFCov.ups (hS S) S.mT S.k j x) =
      u (SFCov.ups (hS S) S.mT S.k (j + 1) (parent S j x)) * transportFromParent S .mean W j x

/-- A complex transformation into the axial gauge satisfies the recursion
on each block on which the two mean transports are defined. -/
theorem FollowsParents.of_axial {p : BPt S} (hW : BlockCharts S p W)
    (hk : BlockCharts S p (W.gauge k)) (ha : AxialOnBlock S p (W.gauge k)) :
    FollowsParents S p W k := by
  intro j hj x hx
  have hy := parent_mem_determining_block S p hj x hx
  have he := block_gauge_child_C S W k (hj.trans_le p.property.1) (parent S j x)
    (hW j hj _ hy) (hk j hj _ hy) (parentCoordinate S j x)
  rw [← parentCoordinate_eq_ofs S (hj.trans_le p.property.1) x] at he
  exact (mul_inv_eq_one.mp (he.symm.trans (ha j hj x hx))).symm

/-- The normalised chain transport has the recursion of `eq:argument-gauge`. -/
theorem FollowsParents.argument (p : BPt S) (U : Config N (SequenceAverages.N0 S)) :
    FollowsParents S p U (blockChainTransport S U) := by
  intro j hj x hx
  have h := retained_axial_representative_recursion S .mean oneC U p hj _
    (parent_mem_determining_block S p hj x hx) (parentCoordinate S j x)
  have hT : blockTransport .mean (averaged S (oneC : Config N (SequenceAverages.N0 S)) j)
      (up (hS S) S.mT S.k j (parent S j x)) (hS S) (parentCoordinate S j x) = 1 :=
    WalkFamilies.transportFromParent_oneC S j x
  simp only [hT, _root_.inv_one, one_mul, axialRepresentative_oneC_eq,
    ← parentCoordinate_eq_ofs S (hj.trans_le p.property.1) x] at h
  exact h

/-- In a refined block the chain is the initial part of the old chain.
The value at the new centre need not be the identity. -/
theorem FollowsParents.restrict_argument {T : Scales} {e e' R R' : ℕ}
    {he : e ≤ T.mT} {he' : e' ≤ T.mT} [NeZero R] [NeZero R']
    {D : DomainSeq T e he R} {D' : DomainSeq T e' he' R'}
    {p : BPt D.toSeqDom} {p' : BPt D'.toSeqDom}
    (hl : p'.val.1 ≤ p.val.1) (hd : D'.toSeqDom.Δy p'.val ⊆ D.toSeqDom.Δy p.val)
    (V : Config N (SequenceAverages.N0 D.toSeqDom)) :
    FollowsParents D'.toSeqDom p' V (blockChainTransport D.toSeqDom V) :=
  fun j hj x hx ↦ FollowsParents.argument p V j (hj.trans_le hl) x (hd hx)

omit [NeZero N] in
/-- The relative transformation of two configurations gives the change
of their transports along the block, including its two end factors. -/
theorem FollowsParents.argument_block {p : BPt S} (hu : FollowsParents S p U u)
    (hk : FollowsParents S p W k) {x y : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ S.Δy p.val) (hy : S.ef y ∈ S.Δy p.val) :
    let q := principalAdmissibleTransformation S .mean U W
    let v := (u x)⁻¹ * u y
    (u x)⁻¹ * k x = (v * ((u y)⁻¹ * k y) * v⁻¹) * (v * (q y)⁻¹ * v⁻¹) * q x := by
  intro q v
  have h : ∀ z, S.ef z ∈ S.Δy p.val →
      k z * (q z)⁻¹ * (u z)⁻¹ =
        (fun a ↦ k a * (q a)⁻¹ * (u a)⁻¹)
          (SFCov.ups (hS S) S.mT S.k p.val.1 (crd S p.val.1 p.val.2)) := by
    intro z hz
    refine eq_centre_of_forall_parent (p := p) (f := fun a ↦ k a * (q a)⁻¹ * (u a)⁻¹) ?_ hz
    intro j hj b hb
    have hq := admissibleTransformationWith_chainRecursion S .mean
      (fun M : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ Logarithm.principalLog (M : Matrix (Fin N) (Fin N) ℂ))
      U W p hj _ (parent_mem_determining_block S p hj b hb) (parentCoordinate S j b)
    dsimp only at hq
    rw [← parentCoordinate_eq_ofs S (hj.trans_le p.property.1) b] at hq
    change q _ = (transportFromParent S .mean U j b)⁻¹ * q _ *
      transportFromParent S .mean W j b at hq
    rw [hk j hj b hb, hu j hj b hb, hq]
    group
  have e := (h x hx).trans (h y hy).symm
  have e' : k x = k y * (q y)⁻¹ * (u y)⁻¹ * u x * q x := by
    rw [← e]
    group
  rw [e']
  unfold v
  group

/-- The relative rotation of the frame (Core, `eq:argument-configuration`). -/
def argumentRotation (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (k : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
  (blockChainTransport S U)⁻¹ * k

omit [NeZero N] in
theorem argumentGauge_frame (W : Config N (SequenceAverages.N0 S)) :
    argumentGauge S U (W.gauge k) = W.gauge (argumentRotation S U k) :=
  Config.gauge_gauge _ _ _

/-- The normalisation at an anchor leaves only the frame transformation. -/
theorem argumentRotation_anchor (p : BPt S) :
    argumentRotation S U k (crd S 0 p.val.2) = k (crd S 0 p.val.2) := by
  rw [argumentRotation, Pi.mul_apply, Pi.inv_apply, blockChainTransport_det_one,
    _root_.inv_one, one_mul]

/-- The transformation is real at real arguments. -/
theorem argumentRotation_real (hU : AxialTransportData G S .mean U)
    {x : Site (SequenceAverages.N0 S)} (hk : k x ∈ G.carrier) :
    argumentRotation S U k x ∈ G.carrier := by
  have hm := ((retained_axial_representative.{0} G S .mean).representative oneC U
    (WalkFamilies.axialTransportData_oneC G S) hU).1 x
  rw [axialRepresentative_oneC_eq] at hm
  exact G.carrier.mul_mem (G.carrier.inv_mem hm) hk

/-- Holomorphy of the rotation is local to the determining block of the site.
The normalisation cancels the site factor of the principal transformation. -/
theorem argumentRotation_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : BPt S} {z : E} {V : E → Config N (SequenceAverages.N0 S)}
    {g : E → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (ha : AxialOnBlock S p U) (hV : AnalyticOnDeterminingBlockAt S p 0 V z)
    (hc : PrincipalAdmissibleTransformationAnalyticChart S .mean U (V z) p)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Δy p.val)
    (hg : AnalyticAt ℂ (fun e ↦ (g e x : Matrix (Fin N) (Fin N) ℂ)) z) :
    AnalyticAt ℂ (fun e ↦ (argumentRotation S (V e) (g e) x : Matrix (Fin N) (Fin N) ℂ)) z := by
  let y := SFCov.ups (hS S) S.mT S.k p.val.1 (crd S p.val.1 p.val.2)
  have hy : S.ef y ∈ S.Δy p.val := by
    change levelPoint S 0 (SFCov.ups (hS S) S.mT S.k p.val.1 _) ∈ _
    rw [levelPoint_ups S p.property.1]
    exact determining_centre_mem S p
  let q := fun e ↦ principalAdmissibleTransformation S .mean U (V e)
  have hu : FollowsParents S p U 1 := by
    intro j hj b hb
    rw [ha j hj b hb, mul_one]
    rfl
  have he (e : E) : blockChainTransport S (V e) x = (q e y)⁻¹ * q e x := by
    have h := hu.argument_block (FollowsParents.argument p (V e)) hx hy
    have hy' : blockChainTransport S (V e) y = 1 := blockChainTransport_fixes S (V e) p
    simpa only [Pi.one_apply, _root_.inv_one, hy', one_mul, mul_one] using h
  have hq : ∀ a, S.ef a ∈ S.Δy p.val →
      AnalyticAt ℂ (fun e ↦ (q e a : Matrix (Fin N) (Fin N) ℂ)) z :=
    principalAdmissibleTransformation_analyticAt_on_determining_block S .mean p
      (fun _ hj ↦ (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
        (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1)))
      (fun _ ↦ U) V z (fun _ _ _ _ ↦ analyticAt_const) hV hc
  simp only [argumentRotation, Pi.mul_apply, Pi.inv_apply, he, mul_inv_rev, inv_inv]
  exact ((hq x hx).val_units_inv.mul (hq y hy)).mul hg

omit [NeZero N] in
/-- Conjugation multiplies an anchor bound by the bound of the adjoint action. -/
theorem AnchorBound.conjugate {a b : (Matrix (Fin N) (Fin N) ℂ)ˣ} {M ε : ℝ}
    (hb : AnchorBound b ε) (ha : AdBound a M) (hM : 0 ≤ M) :
    AnchorBound (a * b * a⁻¹) (M * ε) := by
  have h (c : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hc : ‖c.val - 1‖ ≤ ε) :
      ‖(a * c * a⁻¹).val - 1‖ ≤ M * ε := by
    have e := (ha (c.val - 1)).1.trans (mul_le_mul_of_nonneg_left hc hM)
    simpa only [Ad, mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul] using e
  refine ⟨h b hb.1, ?_⟩
  rw [show (a * b * a⁻¹)⁻¹ = a * b⁻¹ * a⁻¹ by group]
  exact h _ hb.2

omit [NeZero N] in
/-- The product bound in the interior of the block, in both directions. -/
theorem AnchorBound.argument_inside {a b c : (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε t : ℝ}
    (ha : AnchorBound a (2 * ε)) (hb : AnchorBound b (4 * t)) (hc : AnchorBound c (2 * t))
    (hε : ε ≤ 1 / 16) (ht : t ≤ 1 / 16) : AnchorBound (a * b * c) (4 * ε + 12 * t) := by
  have ht₀ : 0 ≤ t := by linarith only [(norm_nonneg _).trans hc.1]
  have he₀ : 0 ≤ ε := by linarith only [(norm_nonneg _).trans ha.1]
  have hn : (1 + 2 * ε) * (1 + 4 * t) * (1 + 2 * t) - 1 ≤ 4 * ε + 12 * t := by
    have h₁ := mul_le_mul_of_nonneg_right ht ht₀
    have h₂ := mul_le_mul_of_nonneg_right hε ht₀
    have h₃ := mul_le_mul_of_nonneg_right hε (sq_nonneg t)
    linarith only [h₁, h₂, h₃, ht₀, he₀]
  refine ⟨(norm_mul_mul_sub_one_le ha.1 hb.1 hc.1).trans hn, ?_⟩
  rw [show (a * b * c)⁻¹ = c⁻¹ * b⁻¹ * a⁻¹ by group]
  exact (norm_mul_mul_sub_one_le hc.2 hb.2 ha.2).trans (by linarith only [hn])

/-- At a site of a block the relative rotation is controlled by its value at
the centre and the size of the change of field (Core, `eq:argument-inside`). -/
theorem argumentGauge_inside (G : GaugeGroup N) (hGc : IsClosed G.mats) (l : ℕ) (hl : 1 ≤ l) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ S : SeqDom, hS S = l → ∀ (p : BPt S)
      (V : Config N (SequenceAverages.N0 S)) (A H : Form1 N (SequenceAverages.N0 S))
      (α a t : ℝ), IsGField G V → 0 ≤ α → α ≤ ρ → 0 ≤ a → a ≤ ρ → 0 ≤ t → t ≤ ρ →
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Δy p.val) μ ν x →
        hs ((plaq V μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          α * (a0 S / sp S.L S.k p.val.1) ^ 2) →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
        A μ x ∈ G.lieC ∧ sp S.L S.k p.val.1 * ‖A μ x‖ ≤ a) →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
        sp S.L S.k p.val.1 * ‖H μ x‖ ≤ t) →
      let U := moveC V (aC S • A)
      let W := moveC U (aC S • H)
      ∀ (u k : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      FollowsParents S p U u → FollowsParents S p W k →
      ∀ x y, S.ef x ∈ S.Δy p.val → S.ef y ∈ S.Δy p.val →
      AdBound ((u x)⁻¹ * u y) 2 → ∀ ε : ℝ, ε ≤ 1 / 16 → AnchorBound ((u y)⁻¹ * k y) ε →
      AnchorBound ((u x)⁻¹ * k x) (4 * ε + C * t) := by
  obtain ⟨r, C, hr, hC, h⟩ := exists_move_of_move_chart G hGc l hl one_pos
  refine ⟨min r (1 / 16 / C), 12 * C, by positivity, by positivity, ?_⟩
  intro S hS p V A H α a t hV hα hαr ha har ht htr hpl hA hH U W u k hu hk x y hx hy hv ε hε he
  have hc := (h S hS p V A H α a t hV hα (le_min_iff.mp hαr).1 ha
    (le_min_iff.mp har).1 ht (le_min_iff.mp htr).1 hpl hA hH).2
  have hCt : C * t ≤ 1 / 16 := (mul_comm _ _).trans_le ((le_div_iff₀ hC).mp (le_min_iff.mp htr).2)
  have hq (z) (hz : S.ef z ∈ S.Δy p.val) :
      AnchorBound (principalAdmissibleTransformation S .mean U W z) (2 * (C * t)) :=
    ⟨(hc _ hz).trans (by linarith only [mul_nonneg hC.le ht]),
      Units.norm_inv_sub_one_le_two_mul _ (hc _ hz) (by linarith only [hCt])⟩
  rw [hu.argument_block hk hx hy, mul_assoc 12]
  exact (he.conjugate hv zero_le_two).argument_inside
    (by rw [show 4 * (C * t) = 2 * (2 * (C * t)) by ring]
        exact (hq y hy).inv.conjugate hv zero_le_two) (hq x hx) hε hCt

omit [NeZero N] in
/-- The product of two small changes of frame. -/
theorem AnchorBound.mul {a b : (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε δ : ℝ}
    (ha : AnchorBound a ε) (hb : AnchorBound b δ) :
    AnchorBound (a * b) ((1 + ε) * (1 + δ) - 1) := by
  have h : ‖(1 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 0 := by simp
  constructor
  · simpa using norm_mul_mul_sub_one_le ha.1 hb.1 h
  · rw [mul_inv_rev, mul_comm (1 + ε)]
    simpa using norm_mul_mul_sub_one_le hb.2 ha.2 h

omit [NeZero N] in
/-- At a boundary centre the factor from the preceding frame is constant
on its block. The outer move supplies the recursion there. -/
theorem FollowsParents.mul_left {p : BPt S} (hu : FollowsParents S p U u)
    (a : (Matrix (Fin N) (Fin N) ℂ)ˣ) : FollowsParents S p U (fun x ↦ a * u x) := by
  intro j hj x hx
  dsimp only
  rw [hu j hj x hx, mul_assoc]

/-- From a bound on the rotation to the bound used for the fluctuation fields
(Core, `lem:argument-gauge`(ii)). -/
theorem argumentRotation_ad {x : Site (SequenceAverages.N0 S)} {K b ε : ℝ}
    (hr : AnchorBound (argumentRotation S U k x) (K * b)) (hK : 0 ≤ K)
    (hb : b ≤ ε) (hs : K * ε ≤ 1) :
    AnchorBound (argumentRotation S U k x) (K * ε) ∧
    AdBound (argumentRotation S U k x) (1 + 3 * K * ε) := by
  have h := AnchorBound.mono (mul_le_mul_of_nonneg_left hb hK) hr
  have hn := (norm_nonneg _).trans h.1
  exact ⟨h, h.adBound (by linarith only [mul_le_mul_of_nonneg_left hs hn])⟩

end CoreLean.WilsonLoop

end
