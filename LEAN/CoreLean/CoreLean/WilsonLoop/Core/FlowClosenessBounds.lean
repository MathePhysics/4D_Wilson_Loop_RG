module

public import CoreLean.WilsonLoop.Core.FlowDistanceStep
public import CoreLean.WilsonLoop.Core.FlowHolderSup
public import CoreLean.WilsonLoop.Core.FlowOutside

/-!
# The field of the flow is close to the move

The field `𝔶 = 𝔶₁` of the flow in `n` steps satisfies `N(𝔶 - 𝒜; x) ≤ C(b/a)^β(x)(n^β_𝒜(x) + e'_E(x))` and
`[𝔶]_β(x) ≤ C sup (n^β_𝒜(x') + e'_E(x'))`, the supremum over the sites `x'` of `Y'` with `|x' - x|₁ ≤ a(x) + a₀`, with a
constant `C` which does not depend on the number of the steps and on `β`.

The bound of the distance from the path of the data after `k` steps is `2(1 + C/n)^k - 1` times the majorant, by induction
on `k`; for `k = n` this is at most `2e^C`.  The field `𝔶` is the form of the product of `e^{ia₀𝒮₁}` and `e^{ia₀𝒜}`, and so
`𝔶 - 𝒜` has the bound of `𝒮₁`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_hasModulusAt_movedForm_sub`
* `CoreLean.WilsonLoop.LocalisedSetting.exists_flow_closeness_bounds`

## References

* Core `lem:collar-flow`(ii), `eq:flow-closeness`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Blocks Lattices LatticeKappa LatticePaths SmallFieldBlocks SequenceAverages SequenceIndex Transports WalkLocal
  RetainedVariational BlockFormDirichlet

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **The modulus of the move in the spacing** (Core, `lem:collar-flow`, (ii)): the first differences of `𝒜` have the
modulus `(r/b)^β` with the factor `(b/a)^β`. -/
theorem sq_mul_gradIncrement_move_le [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ β m : ℝ} {U : Config N S.size}
    {H : Form1 N S.size} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S} {x : Site S.size} (hx : x ∈ 𝔖.Y)
    (hm : (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * 𝔖.linkSource δ β U H E x ≤ m) (hm₀ : 0 ≤ m)
    {z : Site S.size} {γ : List (Bond S.size)} (hγ : IsShortest x z γ) (hd : d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x) :
    𝔖.D.spacingAt x ^ 2 * gradIncrement U H x z γ ≤ m * ((d1 x z : ℝ) / (S.L ^ 𝔖.D'.toDomSeq.sc x : ℕ)) ^ β := by
  have hqx : 0 < 𝔖.D'.spacingAt x / 𝔖.D.spacingAt x := div_pos (𝔖.D'.spacingAt_pos x) (𝔖.D.spacingAt_pos x)
  rcases Nat.eq_zero_or_pos (d1 x z) with h₀ | h₀
  · rw [gradIncrement_of_d1_eq_zero hγ h₀, mul_zero]
    positivity
  have hne : x ≠ z := fun h ↦ by rw [h, d1_self] at h₀; exact absurd h₀ (lt_irrefl 0)
  have hd' : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x := hd.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x))
  have h₁ := gradIncrement_le_unitHolder (𝔖 := 𝔖) (β := β) (U := U) (c := H) (𝔖.mem_X_of_d1_le hx hd') hne hd' hγ
  have h₂ : 𝔖.unitHolder β U H x ≤ 𝔖.linkSource δ β U H E x := by
    have h₃ := add_unitHolder_le_holderUnitNorm (𝔖 := 𝔖) (δ := δ) (β := β) (U := U) (A := H) (x := x)
      (𝔖.Y_subset_plusSites hx)
    rw [𝔖.D'.siteDist_self x, mul_zero, Real.exp_zero, mul_one] at h₃
    have h₄ : 0 ≤ unitNorm U H (𝔖.D.spacingAt x) x := unitNorm_nonneg (𝔖.D.spacingAt_pos x).le
    have h₅ : 0 ≤ 𝔖.dataNorm (δ / 2) E x := dataNorm_nonneg
    unfold linkSource
    linarith only [h₃, h₄, h₅]
  have h₃ : ((d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x) ^ β = (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
      ((d1 x z : ℝ) / (S.L ^ 𝔖.D'.toDomSeq.sc x : ℕ)) ^ β := by
    rw [← Real.mul_rpow hqx.le (by positivity)]
    congr 1
    have h₄ : 𝔖.D'.spacingAt x = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
    have h₅ : 𝔖.D.spacingAt x = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
    have h₆ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
    have h₇ := S.spacing_pos 0
    rw [h₄, h₅]
    push_cast
    field_simp
  rw [h₃] at h₁
  refine h₁.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hqx.le β)
  linarith only [h₄, hm]

/-- **The form of a product against its second factor** (Core, `lem:collar-flow`, (ii): "the field `𝔶 - 𝒜` is `𝒮₁` up to
commutators"), with the modulus `(r/b)^β`, for a field `D` which vanishes on the bonds outside `Y'`. -/
theorem exists_hasModulusAt_movedForm_sub [NeZero N] {L : ℕ} (hL : 1 ≤ L) {δ C₁ : ℝ} (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
      [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → S.L ≤ R * S.L ^ e → 2 * S.L ≤ R' * S.L ^ e' →
      (∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y → 𝔖.D'.toDomSeq.sc x = 0) →
      (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
      ∀ {U : Config N S.size}, IsGField G U → ∀ {ϑ β k φ : ℝ}, 0 < ϑ → ϑ ≤ c → 0 < β → β ≤ 1 → 0 ≤ k → 0 < φ →
      ∀ {H D : Form1 N S.size}, (∀ z ∈ 𝔖.Y, 𝔖.weightedUnitNorm δ U H z ≤ ϑ) →
      (∀ z ∈ 𝔖.Y, unitNorm U D (𝔖.D.spacingAt z) z ≤ C₁ * ϑ) →
      (∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn 𝔖.Y → D b.1 b.2 = 0) → ∀ x ∈ 𝔖.Y,
      (∀ z γ, IsShortest x z γ → d1 x z ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → 𝔖.D.spacingAt x ^ 2 * gradIncrement U H x z γ ≤
        k * ((d1 x z : ℝ) / (S.L ^ 𝔖.D'.toDomSeq.sc x : ℕ)) ^ β) →
      HasModulusAt β U D (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x φ →
      HasModulusAt β U (movedForm (S.spacing 0) D H - H) (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x
        (66000 * (φ + k)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = nearFactor L δ := ⟨_, rfl⟩
  have hF₁ : 1 ≤ F := by rw [hF]; exact one_le_nearFactor hL hδ
  have hF₀ : 0 < F := zero_lt_one.trans_le hF₁
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨CH, hCH⟩ : ∃ CH : ℝ, CH = (L : ℝ) ^ 2 * Real.exp (4 * L * δ) := ⟨_, rfl⟩
  have hCH₀ : 0 < CH := by rw [hCH]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 128 * (CH + F * (C₁ + 1)) := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by rw [hQ]; positivity
  have hFC : C₁ + 1 ≤ F * (C₁ + 1) := le_mul_of_one_le_left (by positivity) hF₁
  refine ⟨1 / Q, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hRM hRM' hsc hX U hU ϑ β k φ hϑ hϑc hβ hβ₁ hk hφ H D hH hD hD0 x hx hHi hDx
  subst hSL
  have hϑQ : Q * ϑ ≤ 1 := by rwa [le_div_iff₀' hQ₀] at hϑc
  have hCHϑ : 0 ≤ CH * ϑ := by positivity
  have hFϑ : 0 < F * ((C₁ + 1) * ϑ) := by positivity
  have hsum : 128 * (CH * ϑ) + 128 * (F * ((C₁ + 1) * ϑ)) ≤ 1 := by rw [hQ] at hϑQ; linarith only [hϑQ]
  have hsum₁ : (C₁ + 1) * ϑ ≤ F * ((C₁ + 1) * ϑ) := by
    have h₁ := mul_le_mul_of_nonneg_right hFC hϑ.le
    linarith only [h₁]
  -- the units
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 𝔖.D.spacingAt x := ⟨_, rfl⟩
  have ha₀ : 0 < a := ha ▸ 𝔖.D.spacingAt_pos x
  have hb₀ := 𝔖.D'.spacingAt_pos x
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = S.L ^ 𝔖.D'.toDomSeq.sc x := ⟨_, rfl⟩
  have hM₀ : 0 < M := by rw [hM]; exact Nat.pow_pos S.L_pos
  have hbM : S.spacing 0 * M = 𝔖.D'.spacingAt x := by
    rw [hM, mul_comm]; push_cast; exact (S.spacing_eq_pow_mul _).symm
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = √(𝔖.D'.spacingAt x / a) := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := by rw [hκ]; exact Real.sqrt_pos.2 (by positivity)
  have hκ₂ : κ ^ 2 = 𝔖.D'.spacingAt x / a := by rw [hκ]; exact Real.sq_sqrt (by positivity)
  have hκa : κ ^ 2 * a = 𝔖.D'.spacingAt x := by rw [hκ₂]; field_simp
  have hκ₁ : κ ≤ 1 := by
    rw [hκ]; refine Real.sqrt_le_one.2 ?_
    rw [div_le_one ha₀, ha]; exact 𝔖.spacingAt_le x
  have hMa : S.spacing 0 * M = κ ^ 2 * a := hbM.trans hκa.symm
  have hxM : d1 x x ≤ M := by rw [d1_self]; exact Nat.zero_le _
  rw [← ha, ← hM] at hDx hHi ⊢
  have hDp (p : Site S.size) (hp : d1 x p ≤ M) : unitNorm U D (κ * a) p ≤ F * ((C₁ + 1) * ϑ) := by
    have hq : 0 ≤ (C₁ + 1) * ϑ := by positivity
    have h₃ := unitNorm_spacing_near_le (𝔖 := 𝔖) hδ hRM (by omega) hX hsc hU (y := D) (A := 0) hD0
      (q := fun _ ↦ (C₁ + 1) * ϑ) (fun _ ↦ hq) (fun z w ↦ mul_le_of_le_one_left hq (Real.exp_le_one_iff.2 (by
        have := mul_nonneg hδ (𝔖.D'.siteDist_nonneg z w)
        linarith only [this])))
      (fun z _ ↦ (weightedUnitNorm_le_iff hq).2 fun y _ ↦ by rw [unitNorm_zero, mul_zero]; exact hq)
      (fun z hz ↦ (hD z hz).trans (by linarith only [hϑ])) hx (hM ▸ hp)
    rw [← hF, ← ha, ← hκ₂, ← hκa] at h₃
    have h₄ := (sq_mul_unitNorm_le (U := U) (c := D) (x := p) ha₀.le hκ₁).trans h₃
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < κ ^ 2)
    linarith only [h₄]
  have hHp (p : Site S.size) (hp : d1 x p ≤ M) : unitNorm U H a p ≤ CH * ϑ := by
    have h₁ := unitNorm_near_of_weighted (𝔖 := 𝔖) (U := U) hδ hRM hRM' hsc hx (hH x hx) (hM ▸ hp)
    rwa [← ha, ← hCH] at h₁
  have hq₂ : F * ((C₁ + 1) * ϑ) ≤ 1 / 128 := by linarith only [hsum, hCHϑ]
  have hH₂ : CH * ϑ ≤ 1 / 128 := by linarith only [hsum, hFϑ]
  refine (HasModulusAt.movedForm_sub_right (X := D) (Y := H) (q₁ := φ) (q₂ := F * ((C₁ + 1) * ϑ)) (k := k) hU ha₀ hκ₀
    hκ₁ hM₀ hMa hβ hβ₁ hφ hDx ?_ hFϑ hq₂ hDp ((hHp x hxM).trans hH₂)
    (fun p hp ↦ (unitNorm_mul_unit_le' hκ₀.le hκ₁).trans
      ((mul_le_of_le_one_left (unitNorm_nonneg ha₀.le) hκ₁).trans ((hHp p hp).trans hH₂))) hk hHi).mono ?_
  · have h₁ := hD x hx
    rw [← ha] at h₁
    linarith only [h₁, hsum₁, hq₂, hϑ]
  · have h₁ := mul_le_mul_of_nonneg_right hq₂ hk
    linarith only [h₁, hk]

/-- **The two bounds of (ii)** (Core, `lem:collar-flow`(ii), `eq:flow-closeness`), for the flow in `n` steps, with the
radius `a(x) + a₀` of the supremum in the second bound. -/
theorem exists_flow_closeness_bounds [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) (hodd : Odd L)
    (C : BaseConstants N L) {βd : ℝ} (hβ : 0 < βd) (hβ₁ : βd < 1) :
    ∃ δ₀ > 0, ∃ n₁ : ℕ, ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {Kd : BackgroundFieldNumbers}, HasSupportMovedMinimiser K hr hG Kd → n₁ ≤ K.eM₁ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 < ν.radius → 0 ≤ ν.bound → ν.βd = βd →
        0 < ν.rate → ν.rate ≤ δ₀ → ∀ {ϑk Cm Cy cg : ℝ}, 0 < ϑk → 0 ≤ Cm → 0 ≤ Cy → 0 ≤ cg →
    ∃ ϑ Cb ϱ : ℝ, 0 < ϑ ∧ 0 ≤ Cb ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → e' ≤ e → 27 ≤ R → 27 ≤ R' →
        L * K.R₂ * K.M₁ ≤ S.L ^ e' → ϱ ≤ (S.L : ℝ) ^ e' →
      ∀ (he₁ : C.P.size.m₁ ≤ e') {M₁ m₀ : ℕ} {gd : CubeGrid S.size} {Y₀ : Finset (Site S.size)},
        m₀ ≤ S.k → 𝔖.IsRefinement M₁ m₀ gd Y₀ →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      (∀ {τ : ℝ}, 0 ≤ τ → τ ≤ ϑk → ∀ {A : Form1 N S.size} {W : Config N S.size},
        IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W →
        HasBaseOperators hG C (𝔖.D'.reblock C.P.size.m₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
          ((U.extend 1).toConfig.cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          ((𝔖.cutCurrent hG W).cast (𝔖.D'.reblock C.P.size.m₁ he₁).size_eq_N0)
          (3 * τ) ((1 + βd) / 2) τ) →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
      ∀ {𝔨 : ComplexData N S → (Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Form1 N S.size →
          Site S.size → Matrix (Fin N) (Fin N) ℂ},
        𝔖.IsGaugeFunction hG C ν he₁ ϑk Cm U Z 𝔨 →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n, n₀ ≤ n → ∀ {τ₀ : ℝ} {I : FlowArgument N S},
        𝔖.IsFlowArgument hG ν ϑ U Z τ₀ I →
        (∀ k ≤ n, 𝔖.IsFlowState hG ν.rate βd Cy cg (U.extend 1).toConfig Z I ((k : ℝ) / n)
          (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k)) →
        (∀ k ≤ n, ∀ x ∈ 𝔖.Y, x ∉ 𝔖.D'.Ω 1 → 𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k x = 1) →
        ∀ {y : Form1 N S.size}, y = logForm I.config (𝔖.flowConfig hG Z I ((1 : ℝ) : ℂ)
          (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n n)) → ∀ β : ℝ, 0 < β → β ≤ βd → ∀ x ∈ 𝔖.Y,
        unitNorm (U.extend 1).toConfig (y - I.move) (𝔖.D.spacingAt x) x ≤
            Cb * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
              (𝔖.holderUnitNorm ν.rate β (U.extend 1).toConfig I.move x + 𝔖.dataNorm (ν.rate / 2) I.exponent x) ∧
          ∀ m : ℝ, (∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
            𝔖.holderUnitNorm ν.rate β (U.extend 1).toConfig I.move x' +
              𝔖.dataNorm (ν.rate / 2) I.exponent x' ≤ m) →
            𝔖.unitHolder β (U.extend 1).toConfig y x ≤ Cb * m := by
  obtain ⟨δ₀, hδ₀, n₁, hstep⟩ := exists_hasModulusAt_distance_step (N := N) hr hG hL hodd C hβ hβ₁
  refine ⟨δ₀, hδ₀, n₁, ?_⟩
  intro K hK Kd hS hn₁ ν hν₀ hν₁ hνr hνb hνβ hδ hδ' ϑk Cm Cy cg hϑk hCm hCy hcg
  obtain ⟨ϑS, Cs, ϱ, hϑS, hCs, hstep⟩ := hstep hK hS hn₁ hν₀ hν₁ hνr hνb hνβ hδ hδ' hϑk hCm hCy hcg
  obtain ⟨cP, hcP, hprod⟩ := exists_hasModulusAt_movedForm_sub (N := N) (G := G) (L := L) (by omega) (δ := ν.rate)
    (C₁ := 2 * (Cy + 1)) hδ.le (by positivity)
  obtain ⟨cO, hcO, hout⟩ := exists_flowConfig_eq_outside (N := N) hr hG hL hK hν₀ hν₁ hνr hνb
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (ν.rate / 2 * (4 * ((L ^ 3 + 1 : ℕ) : ℝ) * L)) := ⟨_, rfl⟩
  have hκ₁ : 1 ≤ κ := by rw [hκ]; exact Real.one_le_exp (by positivity)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = 2 * Real.exp Cs := ⟨_, rfl⟩
  have hΦ₀ : 0 < Φ := by rw [hΦ]; positivity
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE = 66000 * (Φ + 1) := ⟨_, rfl⟩
  have hCE₀ : 0 < CE := by rw [hCE]; positivity
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (min ϑS (min cP cO)) (1 / (1024 * (Cy + 2))) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by rw [hϑ]; positivity
  have hϑ₁ : ϑ ≤ ϑS := hϑ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hϑ₂ : ϑ ≤ cP := hϑ ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hϑ₄ : ϑ ≤ cO := hϑ ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϑ₃ : (Cy + 2) * ϑ ≤ 1 / 1024 := by
    have h₁ : ϑ ≤ 1 / (1024 * (Cy + 2)) := hϑ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁]
  have hL₀ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL₆ : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ hL₀
  refine ⟨ϑ, (1 + 3 * (L : ℝ) ^ 6 * CE) * κ, max ϱ (((L ^ 3 + 1 + 1) * L : ℕ) : ℝ), hϑ₀, by positivity, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hee' hR hR' hsize hϱ he₁ M₁ m₀ gd Y₀ hm₀ hr' heM₁ hsupp t ht htϑ U hU
    hops Z hZ 𝔨 h𝔨
  obtain ⟨h₀, hh₀, hstep⟩ := hstep 𝔖 hSL hee' hR hR' hsize ((le_max_left _ _).trans hϱ) he₁ hm₀ hr' hsupp ht (htϑ.trans hϑ₁) hU hops hZ h𝔨
  obtain rfl := hSL
  subst hνβ
  -- the sizes
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := H.hasCollar
  have hRM := H.two_mul_L_le
  have hLe' : S.L ≤ S.L ^ e' := by
    refine le_trans ?_ hsize
    have h₁ : 0 < K.R₂ * K.M₁ := Nat.mul_pos (by have := K.twentyOne_mul_le_R₂; have := K.M₁_pos; omega)
      K.M₁_pos
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ h₁
  have hfar : (S.L ^ 3 + 1 + 1) * S.L ≤ R' * S.L ^ e' := by
    have h₁ : (S.L ^ 3 + 1 + 1) * S.L ≤ S.L ^ e' := by exact_mod_cast (le_max_right _ _).trans hϱ
    exact h₁.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hRM₁ : S.L ≤ R * S.L ^ e :=
    (hLe'.trans (Nat.pow_le_pow_right S.L_pos hee')).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hX : ∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X := fun x hx z hz ↦
    hr'.mem_X 0 x hx (by rw [𝔖.D.Ω_zero]; exact Finset.mem_univ x) z (by
      rw [pow_zero, mul_one]; exact hz.trans (hL.trans hLe'))
  have hXn : ∀ x ∈ 𝔖.Y, ∀ y, d1 x y ≤ S.L ^ 𝔖.D'.toDomSeq.sc x + 2 → y ∈ 𝔖.X := fun x hx y hy ↦ by
    refine hr'.mem_X (𝔖.D.toDomSeq.sc x) x hx (𝔖.D.toDomSeq.mem_sc x) y
      ((dinf_comm y x).trans_le ((dinf_le_d1 x y).trans (hy.trans ?_)))
    have h₁ : S.L ^ 𝔖.D'.toDomSeq.sc x ≤ S.L ^ 𝔖.D.toDomSeq.sc x := Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)
    have h₂ : 1 ≤ S.L ^ 𝔖.D.toDomSeq.sc x := Nat.one_le_pow _ _ S.L_pos
    have h₃ := Nat.mul_le_mul_right (S.L ^ 𝔖.D.toDomSeq.sc x) (hL.trans hLe')
    omega
  have hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y →
      𝔖.D'.toDomSeq.sc x = 0 := fun x _ p hp hpY ↦ sc_eq_zero_of_notMem hcol hRM hp hpY
  have hUg : IsGField G (U.extend 1).toConfig := (U.extend 1).isGField_toConfig
  have hs₀ := S.spacing_pos 0
  have hYX {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn 𝔖.Y) : b ∈ bondsIn 𝔖.X :=
    mem_bondsIn.2 ⟨𝔖.Y_subset_X (mem_bondsIn.1 hb).1, 𝔖.Y_subset_X (mem_bondsIn.1 hb).2⟩
  have hXN : ∀ x ∈ 𝔖.Y, ∀ y, d1 x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x + 2 → y ∈ 𝔖.X := fun x hx y hy ↦ by
    refine hr'.mem_X (𝔖.D.toDomSeq.sc x) x hx (𝔖.D.toDomSeq.mem_sc x) y
      ((dinf_comm y x).trans_le ((dinf_le_d1 x y).trans (hy.trans ?_)))
    have h₂ : 1 ≤ S.L ^ 𝔖.D.toDomSeq.sc x := Nat.one_le_pow _ _ S.L_pos
    have h₃ := Nat.mul_le_mul_right (S.L ^ 𝔖.D.toDomSeq.sc x) (hL.trans hLe')
    omega
  have hmemX {z : Site S.size} (hz : z ∈ 𝔖.Y) (μ : Fin 4) (y : Site S.size)
      (hy : d1 z y ≤ S.L ^ 𝔖.D'.toDomSeq.sc z + 1) : (μ, y) ∈ bondsIn 𝔖.X := by
    have h₁ : y ∈ 𝔖.X := hXn z hz y (hy.trans (Nat.le_succ _))
    have h₂ : y + unit S.size μ ∈ 𝔖.X := hXn z hz _ (by
      have h₃ := Transports.d1_triangle z y (y + unit S.size μ)
      have h₄ := WalkLocal.d1_add_unit_le y μ
      omega)
    exact mem_bondsIn.2 ⟨h₁, h₂⟩
  -- the number of the steps
  refine ⟨⌈1 / h₀⌉₊ + 1, Nat.succ_pos _, fun n hn τ₀ I hI hst hg₁ y hy β hβ₀ hβd ↦ ?_⟩
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hh : (1 : ℝ) / n ≤ h₀ := by
    have h₁ : 1 / h₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / h₀⌉₊ ≤ n))
    rw [div_le_iff₀ hh₀] at h₁
    rw [div_le_iff₀ hnR]
    linarith only [h₁]
  have hsrc := hI.isFlowSource
  have hsrc' : 𝔖.IsFlowSource ν.rate ϑS U I.move I.exponent :=
    ⟨hsrc.move_mem, hsrc.exponent_mem, hsrc.exponent_eq_zero, fun z hz ↦ (hsrc.norm_le z hz).trans hϑ₁⟩
  have hI' : 𝔖.IsFlowArgument hG ν ϑS U Z τ₀ I :=
    ⟨hI.isFlowBase, hsrc', hI.le.trans hϑ₁, fun b hb ↦ (hI.norm_le b hb).trans hϑ₁⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Site S.size → ℝ,
    ℓ = 𝔖.linkSource ν.rate β (U.extend 1).toConfig I.move I.exponent := ⟨_, rfl⟩
  have hℓ₀ (z : Site S.size) : 0 ≤ ℓ z := by rw [hℓ]; exact linkSource_nonneg
  have hqb (z : Site S.size) : 0 ≤ (𝔖.D'.spacingAt z / 𝔖.D.spacingAt z) ^ β :=
    Real.rpow_nonneg (div_nonneg (𝔖.D'.spacingAt_pos z).le (𝔖.D.spacingAt_pos z).le) β
  have hβ₁' : β ≤ 1 := hβd.trans hβ₁.le
  -- the distance from the path after `k` steps
  have hx₁ : 0 ≤ Cs / n := by positivity
  have hind {η : ℝ} (hη : 0 < η) (k : ℕ) : k ≤ n → ∀ x ∈ 𝔖.Y, HasModulusAt β (U.extend 1).toConfig
      (logForm (expMul (S.spacing 0 : ℂ) ((((k : ℝ) / n : ℝ) : ℂ) • I.move) I.config)
        (𝔖.flowConfig hG Z I (((k : ℝ) / n : ℝ) : ℂ) (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k)))
      (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x
      ((2 * (1 + Cs / n) ^ k - 1) * ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * ℓ x + η)) := by
    induction k with
    | zero =>
      intro _ x _
      have e₀ : (((0 : ℕ) : ℝ) / n : ℝ) = 0 := by rw [Nat.cast_zero, zero_div]
      have e₁ : 𝔖.flowConfig hG Z I ((0 : ℝ) : ℂ) I.gauge = I.config := by
        rw [Complex.ofReal_zero]; exact flowConfig_zero hG hI.isFlowBase
      have e₂ : expMul (S.spacing 0 : ℂ) (((0 : ℝ) : ℂ) • I.move) I.config = I.config := by
        funext μ z
        rw [expMul, Complex.ofReal_zero, zero_smul]
        change expU ((Complex.I * (S.spacing 0 : ℂ)) • (0 : Matrix (Fin N) (Fin N) ℂ)) * I.config μ z = _
        rw [smul_zero, expU_zero, one_mul]
      have e₃ : logForm I.config I.config = 0 := by
        funext μ z
        exact logForm_self_apply rfl
      rw [e₀, show 𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n 0 = I.gauge from rfl, e₁, e₂, e₃]
      have h₁ : 0 ≤ (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * ℓ x + η :=
        add_nonneg (mul_nonneg (hqb x) (hℓ₀ x)) hη.le
      refine ⟨unitNorm_zero.trans_le (by rw [pow_zero]; linarith only [h₁]), fun z γ _ _ ↦ ?_⟩
      rw [gradIncrement_zero, mul_zero, pow_zero]
      refine mul_nonneg (by linarith only [h₁]) (by positivity)
    | succ k ih =>
      intro hk x hx
      have e₁ : (((k + 1 : ℕ) : ℝ)) / n = (k : ℝ) / n + 1 / n := by
        rw [Nat.cast_add, Nat.cast_one, add_div]
      have h₂ : (k : ℝ) / n + 1 / n ≤ 1 := by
        rw [← e₁, div_le_one hnR]; exact_mod_cast hk
      have hp : 1 ≤ (1 + Cs / n) ^ k := one_le_pow₀ (by linarith only [hx₁])
      have h₃ := hstep hI' (s := (k : ℝ) / n) (h := 1 / n) (by positivity) (by positivity) hh h₂
        (hst k (by omega)) (hg₁ k (by omega)) (β := β) (η := η) (φ := 2 * (1 + Cs / n) ^ k - 1) hβ₀ hβd hη
        (by linarith only [hp]) (by rw [← hℓ]; exact ih (by omega)) x hx
      have e₂ : ((1 / n : ℝ) : ℂ) = (n : ℂ)⁻¹ := by push_cast; rw [one_div]
      have e₃ : (((k : ℝ) / n : ℝ) : ℂ) = (k : ℂ) / n := by push_cast; rfl
      have e₄ : 𝔖.stepGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I ((1 / n : ℝ) : ℂ) (((k : ℝ) / n : ℝ) : ℂ)
          (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n k) =
          𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n (k + 1) := by rw [e₂, e₃]; rfl
      rw [e₄, ← Complex.ofReal_add, ← e₁, ← hℓ] at h₃
      refine h₃.mono (le_of_eq ?_)
      congr 1
      rw [pow_succ]
      ring
  -- the configuration at the parameter one
  have hnn : (n : ℝ) / n = 1 := div_self hnR.ne'
  have hst₁ := hst n le_rfl
  rw [hnn] at hst₁
  obtain ⟨W, hW⟩ : ∃ W : Config N S.size, W = 𝔖.flowConfig hG Z I ((1 : ℝ) : ℂ)
    (𝔖.flowGauge hG he₁ (U.extend 1).toConfig Z 𝔨 I n n) := ⟨_, rfl⟩
  obtain ⟨Γ₁, hΓ₁⟩ : ∃ Γ₁ : Config N S.size, Γ₁ = expMul (S.spacing 0 : ℂ) I.move I.config := ⟨_, rfl⟩
  have hone : ((1 : ℝ) : ℂ) • I.move = I.move := by rw [Complex.ofReal_one, one_smul]
  obtain ⟨D, hD⟩ : ∃ D : Form1 N S.size, D = logForm Γ₁ W := ⟨_, rfl⟩
  have hDm {η : ℝ} (hη : 0 < η) (x : Site S.size) (hx : x ∈ 𝔖.Y) : HasModulusAt β (U.extend 1).toConfig D
      (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x
      (Φ * ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * ℓ x + η)) := by
    have h₁ := hind hη n le_rfl x hx
    rw [hnn, hone, ← hΓ₁, ← hW, ← hD] at h₁
    refine h₁.mono (mul_le_mul_of_nonneg_right ?_ (add_nonneg (mul_nonneg (hqb x) (hℓ₀ x)) hη.le))
    have h₂ : (1 + Cs / n) ^ n ≤ Real.exp Cs := by
      have h₃ : 1 + Cs / n ≤ Real.exp (Cs / n) := by
        have h₄ := Real.add_one_le_exp (Cs / n)
        linarith only [h₄]
      refine (pow_le_pow_left₀ (by linarith only [hx₁]) h₃ n).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [hΦ]
    linarith only [h₂]
  clear hind
  rw [← hW] at hy
  have hCyϑ : 0 ≤ Cy * ϑ := mul_nonneg hCy hϑ₀.le
  have hmove₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖I.move b.1 b.2‖ ≤ ϑ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hs₀.le).trans (hI.norm_le b hb)
  have hy₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖y b.1 b.2‖ ≤ (Cy + 1) * ϑ := by
    rw [hy, hW]
    exact hst₁.mul_norm_form_le hG hCy hϑ₀.le (by linarith only [hϑ₃, hCyϑ]) zero_le_one le_rfl
      (fun x hx ↦ hsrc.norm_le x hx) hmove₀ b hb
  have hDy (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      D b.1 b.2 = movedForm (S.spacing 0) y (-I.move) b.1 b.2 ∧
      W b.1 b.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • D b.1 b.2) * Γ₁ b.1 b.2 := by
    rw [hD, hΓ₁]
    refine logForm_path_eq (V := I.config) (W := W) (y := y) (K := I.move) (μ := b.1) (x := b.2)
      ((hy₀ b hb).trans (by linarith only [hϑ₃, hϑ₀])) ((hmove₀ b hb).trans (by linarith only [hϑ₃, hCyϑ, hϑ₀])) ?_
    rw [hy, hW]
    exact hst₁.eq_expMul b hb
  have hDn (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖D b.1 b.2‖ ≤ 1 / 256 := by
    rw [(hDy b hb).1]
    have h₁ := mul_norm_movedForm_le (S := S) (A := y) (A' := -I.move) (μ := b.1) (x := b.2)
      (le_refl (S.spacing 0)) (hy₀ b hb) (η' := ϑ)
      (by rw [Pi.neg_apply, Pi.neg_apply, norm_neg]; exact hmove₀ b hb)
      (by linarith only [hϑ₃, hϑ₀]) (by linarith only [hϑ₃, hCyϑ, hϑ₀])
    linarith only [h₁, hϑ₃]
  -- `𝔶` is the form of the product
  have hyD (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      y b.1 b.2 = movedForm (S.spacing 0) D I.move b.1 b.2 := by
    have h₁ := hDn b hb
    have h₂ : S.spacing 0 * ‖I.move b.1 b.2‖ ≤ 1 / 256 := (hmove₀ b hb).trans (by linarith only [hϑ₃, hCyϑ, hϑ₀])
    rw [hy]
    refine logForm_eq_of_eq_expU_mul ?_ ?_
    · rw [expU_movedForm (by linarith only [h₁]) (by linarith only [h₂]), mul_assoc, (hDy b hb).2, hΓ₁]
      rfl
    · have h₃ := mul_norm_movedForm_le (S := S) (le_refl (S.spacing 0)) h₁ h₂ le_rfl le_rfl
      linarith only [h₃, Real.log_two_gt_d9]
  have hD0 (b : Fin 4 × Site S.size) (_ : b ∈ bondsIn 𝔖.X) (hb : b ∉ bondsIn 𝔖.Y) : D b.1 b.2 = 0 := by
    rw [hD]
    refine logForm_self_apply ?_
    rw [hW, hΓ₁]
    refine (ite_eq_right hb).trans ?_
    rw [hone]
  have hHu (z : Site S.size) (hz : z ∈ 𝔖.Y) : 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move z ≤ ϑ := by
    have h₁ := hsrc.norm_le z hz
    have h₂ : 0 ≤ 𝔖.dataNorm ν.rate I.exponent z := dataNorm_nonneg
    linarith only [h₁, h₂]
  have hDu (z : Site S.size) (hz : z ∈ 𝔖.Y) :
      unitNorm (U.extend 1).toConfig D (𝔖.D.spacingAt z) z ≤ 2 * (Cy + 1) * ϑ := by
    have hz₀ : d1 z z ≤ S.L ^ 𝔖.D'.toDomSeq.sc z + 1 := by rw [d1_self]; exact Nat.zero_le _
    have hz₁ (i : Fin 4) : d1 z (z + unit S.size i) ≤ S.L ^ 𝔖.D'.toDomSeq.sc z + 1 :=
      (WalkLocal.d1_add_unit_le z i).trans (Nat.le_add_left 1 _)
    rw [unitNorm_congr_star (c := D) (c' := movedForm (S.spacing 0) y (-I.move))
      (fun μ ↦ (hDy (μ, z) (hmemX hz μ z hz₀)).1)
      (fun μ i ↦ (hDy (μ, z + unit S.size i) (hmemX hz μ _ (hz₁ i))).1)]
    have h₁ : unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt z) z ≤ Cy * ϑ := by
      have h₂ := (hst₁.isFormBoundAt z hz).1
      rw [← hW, ← hy, mul_one] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_left (hsrc.norm_le z hz) hCy)
    have h₂ : unitNorm (U.extend 1).toConfig (-I.move) (𝔖.D.spacingAt z) z ≤ ϑ := by
      rw [unitNorm_neg]
      exact (unitNorm_le_weightedUnitNorm (δ := ν.rate) (U := (U.extend 1).toConfig) (A := I.move) hz).trans (hHu z hz)
    have h₃ := unitNorm_movedForm_le (a := 𝔖.D.spacingAt z) (x := z) (A := y) (A' := -I.move) hUg
      (S.spacing_monotone (Nat.zero_le _) : S.spacing 0 ≤ 𝔖.D.spacingAt z)
      (h₁.trans (by linarith only [hϑ₃, hϑ₀])) (h₂.trans (by linarith only [hϑ₃, hCyϑ, hϑ₀]))
    linarith only [h₁, h₂, h₃]
  -- `𝔶 - 𝒜` with the modulus
  have hEη {η : ℝ} (hη : 0 < η) (x : Site S.size) (hx : x ∈ 𝔖.Y) : HasModulusAt β (U.extend 1).toConfig (y - I.move)
      (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x
      (CE * ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * ℓ x + η)) := by
    have hμ : 0 < (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * ℓ x + η :=
      add_pos_of_nonneg_of_pos (mul_nonneg (hqb x) (hℓ₀ x)) hη
    have h₁ := hprod 𝔖 rfl hRM₁ hRM hsc hX hUg hϑ₀ hϑ₂ hβ₀ hβ₁' hμ.le (mul_pos hΦ₀ hμ) hHu hDu hD0 x hx
      (fun z γ hγ hd ↦ sq_mul_gradIncrement_move_le (δ := ν.rate) (E := I.exponent) hx
        (by rw [← hℓ]; exact le_add_of_nonneg_right hη.le) hμ.le hγ hd) (hDm hη x hx)
    refine (h₁.congr (c' := y - I.move) fun μ w hw ↦ ?_).mono (le_of_eq (by rw [hCE]; ring))
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hyD (μ, w) (hmemX hx μ w hw)]
  have hE (x : Site S.size) (hx : x ∈ 𝔖.Y) : HasModulusAt β (U.extend 1).toConfig (y - I.move)
      (𝔖.D.spacingAt x) (S.L ^ 𝔖.D'.toDomSeq.sc x) x
      (CE * ((𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β * ℓ x)) := by
    refine ⟨le_of_forall_pos_le_add fun η hη ↦ ?_, fun z γ hγ hd ↦ le_of_forall_pos_le_add fun η hη ↦ ?_⟩
    · refine (hEη (div_pos hη hCE₀) x hx).1.trans (le_of_eq ?_)
      rw [mul_add, mul_div_cancel₀ _ hCE₀.ne']
    · refine ((hEη (div_pos hη hCE₀) x hx).2 z γ hγ hd).trans ?_
      rw [mul_add, mul_div_cancel₀ _ hCE₀.ne', add_mul]
      refine add_le_add le_rfl (mul_le_of_le_one_right hη.le (Real.rpow_le_one (by positivity) ?_ hβ₀.le))
      have h₁ : (0 : ℝ) < (S.L ^ 𝔖.D'.toDomSeq.sc x : ℕ) := by exact_mod_cast Nat.pow_pos S.L_pos
      rw [div_le_one h₁]
      exact_mod_cast hd
  have hE0 (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) (hbY : b ∉ bondsIn 𝔖.Y) :
      (y - I.move) b.1 b.2 = 0 := by
    rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero, hy]
    refine logForm_eq_of_eq_expU_mul ?_
      (((hmove₀ b hb).trans (by linarith only [hϑ₃, hCyϑ, hϑ₀] : ϑ ≤ 1 / 2)).trans_lt
        (by linarith only [Real.log_two_gt_d9]))
    rw [hW]
    refine (ite_eq_right hbY).trans ?_
    rw [hone]
    rfl
  have hCb : CE ≤ (1 + 3 * (S.L : ℝ) ^ 6 * CE) * κ := by
    have h₁ := mul_le_mul_of_nonneg_right hL₆ hCE₀.le
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hκ₁)
    linarith only [h₁, hCE₀]
  -- next to the boundary `𝔶 = 𝒜`, or the unit is at most `L a₀` and the sources are comparable
  have hedge (x : Site S.size) (hx : x ∈ 𝔖.Y) (m : ℝ) (hm : ℓ x ≤ m) (w : Site S.size) (hw : w ∈ 𝔖.Y) (z : Site S.size)
      (hz : z ∉ 𝔖.Y) (hzw : d1 z w ≤ 1) (hxz : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (μ : Fin 4) :
      (y - I.move) μ w = 0 ∨ ℓ w ≤ κ * m := by
    have hwX : (μ, w) ∈ bondsIn 𝔖.X := hmemX hw μ w (by rw [d1_self]; exact Nat.zero_le _)
    by_cases hwY : (μ, w) ∈ bondsIn 𝔖.Y
    swap
    · exact Or.inl (hE0 (μ, w) hwX hwY)
    have hsc₀ (v : Site S.size) (hv : v ∈ 𝔖.Y) (hvz : d1 v z ≤ 2) : 𝔖.D'.toDomSeq.sc v = 0 := by
      by_contra h
      have h₁ : S.L ≤ S.L ^ 𝔖.D'.toDomSeq.sc v := Nat.le_self_pow h _
      exact h (hsc v hv z (by omega) hz)
    have hwz : d1 w z ≤ 1 := (d1_comm w z).trans_le hzw
    have hsw : 𝔖.D'.toDomSeq.sc w = 0 := hsc₀ w hw (by omega)
    have hsw' : 𝔖.D'.toDomSeq.sc (w + unit S.size μ) = 0 := hsc₀ _ (mem_bondsIn.1 hwY).2 (by
      have h₁ := Transports.d1_triangle (w + unit S.size μ) w z
      have h₂ := WalkLocal.d1_add_unit_le w μ
      rw [Transports.d1_comm] at h₂
      omega)
    have hΩ {v : Site S.size} (h : 𝔖.D'.toDomSeq.sc v = 0) : v ∉ 𝔖.D'.Ω 1 := fun h₁ ↦ by
      have h₂ : 1 ≤ 𝔖.D'.toDomSeq.sc v := (𝔖.D'.toDomSeq.mem_iff v 1).1 h₁
      omega
    have hwn := hg₁ n le_rfl
    have hval := hout 𝔖 rfl hR' hsize hsupp ht (htϑ.trans hϑ₄) hU hZ hϑ₀.le hϑ₄ hI (b := (μ, w)) hwY (hΩ hsw) (hΩ hsw')
      (hwn w hw (hΩ hsw)) (hwn _ (mem_bondsIn.1 hwY).2 (hΩ hsw'))
    by_cases hEc : I.exponent 0 μ (w.cast S.cellNum_zero.symm) = 0
    · left
      rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero, hy]
      refine logForm_eq_of_eq_expU_mul ?_ (((hmove₀ (μ, w) hwX).trans
        (by linarith only [hϑ₃, hCyϑ, hϑ₀] : ϑ ≤ 1 / 2)).trans_lt (by linarith only [Real.log_two_gt_d9]))
      rw [hW]
      refine hval.trans ?_
      change expU (Complex.I • I.exponent 0 μ (w.cast S.cellNum_zero.symm)) * _ = _
      rw [hEc, smul_zero, expU_zero, one_mul]
      rfl
    · right
      -- the unit at `w` is at most `L a₀`
      have h₁ : 𝔖.D.spacingAt w ≤ S.L * S.spacing 0 := by
        by_contra! h
        refine hEc (hsrc.exponent_eq_zero 0 (Nat.zero_le _) (μ, w.cast S.cellNum_zero.symm)
          (DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨hΩ hsw, hΩ hsw'⟩) (Scales.mem_bondsWithin.2
            ⟨(S.centre_cells_zero_cast w).symm ▸ hw, (S.centre_cells_zero_cast_add_unit w μ).symm ▸ (mem_bondsIn.1 hwY).2⟩)
          ⟨_, Or.inl rfl, ?_⟩)
        change 𝔖.D'.spacingAt ((S.cells 0 (Nat.zero_le _)).centre (w.cast S.cellNum_zero.symm)) <
          (S.L : ℝ)⁻¹ * 𝔖.D.spacingAt ((S.cells 0 (Nat.zero_le _)).centre (w.cast S.cellNum_zero.symm))
        rw [S.centre_cells_zero_cast w]
        have h₂ : 𝔖.D'.spacingAt w = S.spacing 0 := congrArg S.spacing hsw
        rw [h₂, lt_inv_mul_iff₀ (by exact_mod_cast S.L_pos)]
        exact h
      have h₂ : 𝔖.D.spacingAt z ≤ S.L * 𝔖.D.spacingAt w := 𝔖.D.spacingAt_le_mul_spacingAt hRM₁
        ((dinf_le_d1 w z).trans (hwz.trans (Nat.one_le_pow _ _ S.L_pos)))
      have h₃ : 𝔖.D.spacingAt x ≤ S.L * 𝔖.D.spacingAt z := 𝔖.D.spacingAt_le_mul_spacingAt hRM₁
        ((dinf_comm z x).trans_le ((dinf_le_d1 x z).trans hxz))
      have h₄ : S.L ^ 𝔖.D.toDomSeq.sc x ≤ S.L ^ 3 := by
        have hL' : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
        have h₅ := mul_le_mul_of_nonneg_left h₁ hL'
        have h₆ := mul_le_mul_of_nonneg_left (h₂.trans h₅) hL'
        have h₇ : 𝔖.D.spacingAt x = (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x * S.spacing 0 := S.spacing_eq_pow_mul _
        have h₈ : (S.L : ℝ) ^ 𝔖.D.toDomSeq.sc x * S.spacing 0 ≤ (S.L : ℝ) ^ 3 * S.spacing 0 := by
          rw [← h₇]; exact (h₃.trans h₆).trans (le_of_eq (by ring))
        exact_mod_cast le_of_mul_le_mul_right h₈ hs₀
      have h₅ : dinf x w ≤ (S.L ^ 3 + 1) * S.L ^ 𝔖.D'.toDomSeq.sc x := by
        have h₆ := Transports.d1_triangle x z w
        have h₇ := dinf_le_d1 x w
        exact (by omega : dinf x w ≤ S.L ^ 3 + 1).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos S.L_pos))
      have h₆ := 𝔖.D'.siteDist_le_of_dinf_le (c := S.L ^ 3 + 1) hfar h₅
      have h₇ := 𝔖.linkSource_le_mul_exp (β := β) hδ.le (U.extend 1).toConfig I.move I.exponent x w
      rw [hℓ] at hm ⊢
      have h₈ : Real.exp (ν.rate / 2 * 𝔖.D'.siteDist x w) ≤ κ := by
        rw [hκ]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h₆ (by positivity))
      exact h₇.trans (mul_le_mul h₈ hm linkSource_nonneg (zero_le_one.trans hκ₁))
  intro x hx
  refine ⟨(hE x hx).1.trans ?_, fun m hm ↦ ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_right hCb (mul_nonneg (hqb x) (hℓ₀ x))
    rw [hℓ] at h₁ ⊢
    unfold linkSource at h₁ ⊢
    linarith only [h₁]
  · have hm' (x' : Site S.size) (hx' : x' ∈ 𝔖.Y) (hd : d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : ℓ x' ≤ m := by
      rw [hℓ]; exact hm x' hx' hd
    have hxm : ℓ x ≤ m := hm' x hx (by rw [d1_self]; exact Nat.zero_le _)
    have hκm (x' : Site S.size) (_ : x' ∈ 𝔖.Y) (_ : d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : m ≤ κ * m :=
      le_mul_of_one_le_left ((hℓ₀ x).trans hxm) hκ₁
    have h₁ := 𝔖.unitHolder_add_le_of_hasModulusAt hRM₁ (by omega) hXN hsc hUg hβ₀ hβ₁' hCE₀.le (H := I.move)
      (E := y - I.move) (ℓ := ℓ) hℓ₀ hE0 hE hx ?_ (m := κ * m) (fun x' hx' hd ↦ (hm' x' hx' hd).trans (hκm x' hx' hd))
      (hedge x hx m hxm)
    · rw [add_sub_cancel] at h₁
      exact h₁.trans_eq (mul_assoc _ _ _).symm
    · have h₃ := add_unitHolder_le_holderUnitNorm (𝔖 := 𝔖) (δ := ν.rate) (β := β) (U := (U.extend 1).toConfig)
        (A := I.move) (x := x) (𝔖.Y_subset_plusSites hx)
      rw [𝔖.D'.siteDist_self x, mul_zero, Real.exp_zero, mul_one] at h₃
      have h₄ : 0 ≤ unitNorm (U.extend 1).toConfig I.move (𝔖.D.spacingAt x) x :=
        unitNorm_nonneg (𝔖.D.spacingAt_pos x).le
      have h₅ : 0 ≤ 𝔖.dataNorm (ν.rate / 2) I.exponent x := dataNorm_nonneg
      rw [hℓ]
      unfold linkSource
      linarith only [h₃, h₄, h₅]

end CoreLean.WilsonLoop.LocalisedSetting

end

end
