module

public import CoreLean.LAFieldBounds
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.PlainOperationHolder

/-!
# The relative field in the plain frame

Core, `lem:chain-far`, `eq:chain-far-bound`. Change the connection twice,
first by the plain comparison field and then by the field of the plain
frame. In between, transport both first differences by the same gauge
transformation at the first site of the path.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa RetainedSmallField PairConcrete

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
  {D : DomainSeq S e he R} {U V W : Config N S.size} {X Y : Finset (Site S.size)}
  {F H P A : Form1 N S.size} {x z : Site S.size} {γ : List (Bond S.size)}
  {k w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {a : ℝ}

/-- In a common gauge the whole increment transforms at the initial
site. The form and the connection need only agree on the two stars and
along the path. -/
theorem plainGauge_increment (hv : EqOnBondsIn Y V (U.gauge k))
    (hf : ∀ y ∈ Y, ∀ μ, F μ y = Ad (k y) (H μ y))
    (hx : x ∈ Y) (hx' : ∀ μ, x + unit _ μ ∈ Y)
    (hz : z ∈ Y) (hz' : ∀ μ, z + unit _ μ ∈ Y)
    (hγ : IsShortest x z γ) (hp : ∀ b ∈ γ, b.site ∈ Y ∧ b.plus ∈ Y)
    {M : ℝ} (hM : 0 ≤ M) (hk : ∀ B, ‖Ad (k x) B‖ ≤ M * ‖B‖) :
    gradIncrement V F x z γ ≤ M * gradIncrement U H x z γ := by
  have eq (y) (hy : y ∈ Y) (hy' : ∀ μ, y + unit _ μ ∈ Y) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) V F i y = Ad (k y) (gradU (S.spacing 0 : ℂ) U H i y) := by
    rw [← gradU_gauge, gradU_congr_of_eqOnBondsIn hv _ hy hy', gradU, gradU, Dfw, Dfw,
      hf y hy, hf _ (hy' i.1)]
    rfl
  rw [gradIncrement]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM gradIncrement_nonneg)).2 fun i ↦ ?_
  rw [eq x hx hx', eq z hz hz', Config.hol_congr hv hp, Ad_hol_gauge_sub hγ.isPathFromTo]
  exact (hk _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm
    (fun i ↦ Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U H i z) -
      gradU (S.spacing 0 : ℂ) U H i x) i) hM)

private theorem plainUnit_congr {y : Site S.size} (hy : y ∈ Y)
    (hy' : ∀ μ, y + unit _ μ ∈ Y) (hf : ∀ p ∈ Y, ∀ μ, F μ p = H μ p) :
    unitNorm V F a y = unitNorm V H a y := by
  simp only [unitNorm, gradU, Dfw, hf y hy, hf _ (hy' _)]

variable [NeZero N]

/-- The two changes of connection of `eq:chain-far-bound`. The constants
`2` and `16` are the adjoint bounds of the two transformations. -/
theorem plainFrame_increment (hU : IsGField G U) (hV : IsGField G V)
    (ha : S.spacing 0 ≤ a) (hγ : IsShortest x z γ)
    (hstar : ∀ y, d1 x y ≤ d1 x z → y ∈ Y ∧ ∀ μ, y + unit _ μ ∈ Y)
    (hp : EqOnBondsIn Y W ((expMul (S.spacing 0 : ℂ) P V).gauge w))
    (hk : EqOnBondsIn Y W ((expMul (S.spacing 0 : ℂ) A U).gauge k))
    (hw : ∀ y ∈ Y, ∀ B, ‖Ad (w y) B‖ ≤ 2 * ‖B‖ ∧ ‖Ad (w y)⁻¹ B‖ ≤ 2 * ‖B‖)
    (hu : ∀ y ∈ Y, ∀ B, ‖Ad (k y)⁻¹ B‖ ≤ 16 * ‖B‖)
    (hP : ∀ y, d1 x y ≤ d1 x z → unitNorm V P a y ≤ 1 / 32)
    (hA : ∀ y, d1 x y ≤ d1 x z → unitNorm U A a y ≤ 1 / 32)
    {w' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {t : Site S.size → ℝ}
    {W' : Config N S.size} (hm : D.IsSmoothLayerMove G Y W t H w' W')
    (hf : ∀ y ∈ Y, ∀ μ, H μ y = Ad (w y) (F μ y))
    {ε : ℝ} (ht : ∀ y, d1 x y ≤ d1 x z → a ≤ D.spacingAt y ∧ t y ≤ ε)
    {ω : ℝ} (hω : S.spacing 0 * d1 x z / a ≤ ω) (hd : S.spacing 0 * d1 x z ≤ a) :
    a ^ 2 * gradIncrement U (AdF1 (fun y ↦ (k y)⁻¹) H) x z γ ≤
      32 * (a ^ 2 * gradIncrement V F x z γ) + 400 * ε * ω := by
  have h₀ := (S.spacing_pos 0).trans_le ha
  have hx : d1 x x ≤ d1 x z := by simp [d1_self]
  have he : 0 ≤ ε := (norm_nonneg _).trans
    ((hm.norm_gauge_sub_one_le (hstar _ hx).1).trans (ht _ hx).2)
  have ho : 0 ≤ ω := le_trans (by have := S.spacing_pos 0; positivity) hω
  have hb (y) (hy : d1 x y ≤ d1 x z) (ν) : (ν, y) ∈ bondsIn Y :=
    mem_bondsIn.2 ⟨(hstar y hy).1, (hstar y hy).2 ν⟩
  have hn (y) (hy : d1 x y ≤ d1 x z) : unitNorm V F a y ≤ 6 * ε := by
    have h := (hm.relative_to_plain hp zero_le_two (fun y hy B ↦ (hw y hy B).2)).2 y (hb y hy)
    rw [plainUnit_congr (H := F) (hstar y hy).1 (hstar y hy).2
      (fun p h μ ↦ by rw [AdF1, hf p h, Ad_inv_Ad])] at h
    have h' := unitNorm_le_expMul (c := F) hV ha le_rfl
      (fun μ ↦ (mul_norm_le_unitNorm h₀.le μ).trans (hP y hy))
    have h'' := (unitNorm_mono_unit h₀.le (ht y hy).1).trans h
    linarith only [h', h'', (ht y hy).2]
  let B := AdF1 (fun y ↦ (k y)⁻¹) H
  have hn' (y) (hy : d1 x y ≤ d1 x z) : unitNorm U B a y ≤ 48 * ε := by
    have h := (hm.relative_to_plain hk (by norm_num : (0 : ℝ) ≤ 16) hu).2 y (hb y hy)
    have h' := unitNorm_le_expMul (c := B) hU ha le_rfl
      (fun μ ↦ (mul_norm_le_unitNorm h₀.le μ).trans (hA y hy))
    have h'' := (unitNorm_mono_unit h₀.le (ht y hy).1).trans h
    linarith only [h', h'', (ht y hy).2]
  have hv := sq_mul_abs_gradIncrement_expMul_sub_le hV ha le_rfl hγ hd hP hn
  have hu' := sq_mul_abs_gradIncrement_expMul_sub_le hU ha le_rfl hγ hd hA hn'
  let r := k⁻¹ * w
  have hEq : EqOnBondsIn Y (expMul (S.spacing 0 : ℂ) A U)
      ((expMul (S.spacing 0 : ℂ) P V).gauge r) := by
    have h := (hk.symm.trans hp).gauge (u := k⁻¹) (v := k⁻¹) (fun _ _ ↦ rfl)
    rw [Config.gauge_gauge_inv, Config.gauge_gauge] at h
    exact h
  have hB : ∀ p ∈ Y, ∀ μ, B μ p = Ad (r p) (F μ p) := by
    intro p h μ
    simp only [B, AdF1, r, Pi.mul_apply, Pi.inv_apply, Ad_mul, hf p h]
  have had (M) : ‖Ad (r x) M‖ ≤ 32 * ‖M‖ := by
    have hmem := (hstar x hx).1
    rw [show r x = (k x)⁻¹ * w x from rfl, Ad_mul]
    exact (hu _ hmem _).trans (by linarith only [(hw x hmem M).1])
  have hpath : ∀ b ∈ γ, b.site ∈ Y ∧ b.plus ∈ Y := by
    intro b hb'
    obtain ⟨h₁,h₂⟩ := between_of_shortest hγ b hb'
    exact ⟨(hstar _ (by omega)).1, (hstar _ (by omega)).1⟩
  have h := plainGauge_increment hEq hB (hstar _ hx).1 (hstar _ hx).2
    (hstar _ le_rfl).1 (hstar _ le_rfl).2 hγ hpath (by norm_num) had
  rw [← abs_of_nonneg (sq_nonneg a), ← abs_mul] at hv hu'
  change a ^ 2 * gradIncrement U B x z γ ≤ _
  linarith only [(abs_le.mp hv).2, (abs_le.mp hu').1,
    mul_le_mul_of_nonneg_left h (sq_nonneg a), mul_le_mul_of_nonneg_left hω he, mul_nonneg he ho]

omit [NeZero N] in
private theorem plainIncrement_cast {n n' : ℕ} [NeZero n] [NeZero n'] (e : n = n')
    {x z : Site n} {γ : List (Bond n')} (hγ : IsShortest (x.cast e) (z.cast e) γ)
    (U : Config N n) (H : Form1 N n) (b : ℂ) (i : Fin 4 × Fin 4) :
    ∃ γ' : List (Bond n), IsShortest x z γ' ∧
      ‖Ad ((U.cast e).hol γ) (gradU b (U.cast e) (Form1.cast e H) i (z.cast e)) -
        gradU b (U.cast e) (Form1.cast e H) i (x.cast e)‖ =
      ‖Ad (U.hol γ') (gradU b U H i z) - gradU b U H i x‖ := by
  subst e
  exact ⟨γ, hγ, rfl⟩

/-- The pointwise bounds in a fixed unit on a set of sites imply the
three bounds on its closed union of cells. -/
theorem plainFieldBounds {e₀ R₀ : ℕ} {he₀ : e₀ ≤ S.mT} [NeZero R₀]
    (D₀ : DomainSeq S e₀ he₀ R₀) {m : ℕ} {β b : ℝ} (hb : 0 ≤ b)
    (hr : 4 * S.L ^ m < S.size)
    (hn : ∀ x ∈ X, unitNorm U H (S.spacing m) x ≤ b)
    (hi : ∀ x ∈ X, ∀ z ∈ X, ∀ γ, IsShortest x z γ → d1 x z ≤ S.L ^ m →
      S.spacing m ^ 2 * gradIncrement U H x z γ ≤ b * ((d1 x z : ℝ) / S.L ^ m) ^ β) :
    FieldBounds D₀.toSeqDom (S.toTorus X) m (U.cast D₀.size_eq_N0) β b
      (Form1.cast D₀.size_eq_N0 H) := by
  have hX : fineSet D₀.toSeqDom (S.toTorus X) = _ := D₀.ef_preimage_toTorus X
  have ha : aC D₀.toSeqDom = (S.spacing 0 : ℂ) := congrArg Complex.ofReal D₀.a0_toSeqDom
  have h₀ := S.spacing_pos m
  refine FieldBounds.of_pointwise hb (hr.trans_eq D₀.size_eq_N0) ?_ ?_ ?_
  · rw [hX]
    rintro _ ⟨x, hx, rfl⟩
    simp only [D₀.sp_toSeqDom, Form1.cast_apply_cast]
    exact (le_add_of_nonneg_right (by positivity)).trans (hn x hx)
  · rw [hX]
    rintro _ ⟨x, hx, rfl⟩
    simp only [D₀.sp_toSeqDom, ha, Dfw_cast]
    exact (le_add_of_nonneg_left (mul_nonneg h₀.le (norm_nonneg _))).trans (hn x hx)
  · rw [hX]
    rintro i _ _ γ ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩ _ hd hγ _
    obtain ⟨γ', hγ', eq⟩ := plainIncrement_cast D₀.size_eq_N0 hγ U H (S.spacing 0) i
    rw [d1_cast] at hd
    rw [ha, D₀.sp_toSeqDom, d1_cast]
    refine le_trans ?_ (hi x hx z hz γ' hγ' hd)
    exact mul_le_mul_of_nonneg_left (eq.trans_le (norm_le_pi_norm
      (fun j ↦ Ad (U.hol γ') (gradU (S.spacing 0 : ℂ) U H j z) -
        gradU (S.spacing 0 : ℂ) U H j x) i)) (sq_nonneg _)

/-- The field input of `keptPieceDisc` from a comparison of two moves.
The logarithm estimate is `IsComparisonMap.plainLog_decay`. The same
bound in units of the layer suffices at any finer reading scale. -/
theorem plainFrame_fieldBounds {e₀ R₀ : ℕ} {he₀ : e₀ ≤ S.mT} [NeZero R₀]
    (D₀ : DomainSeq S e₀ he₀ R₀) {m : ℕ} {β b ε K : ℝ} (hβ : β ≤ 1) (hβ₀ : 0 ≤ β)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (hb : (32 * K + 400) * ε ≤ b)
    (hr : 4 * S.L ^ m < S.size) (hU : IsGField G U) (hV : IsGField G V)
    (hp : EqOnBondsIn Y W ((expMul (S.spacing 0 : ℂ) P V).gauge w))
    (hk : EqOnBondsIn Y W ((expMul (S.spacing 0 : ℂ) A U).gauge k))
    (hw : ∀ y ∈ Y, ∀ B, ‖Ad (w y) B‖ ≤ 2 * ‖B‖ ∧ ‖Ad (w y)⁻¹ B‖ ≤ 2 * ‖B‖)
    (hu : ∀ y ∈ Y, ∀ B, ‖Ad (k y)⁻¹ B‖ ≤ 16 * ‖B‖)
    {w' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {t : Site S.size → ℝ}
    {W' : Config N S.size} (hm : D.IsSmoothLayerMove G Y W t H w' W')
    (hf : ∀ y ∈ Y, ∀ μ, H μ y = Ad (w y) (F μ y))
    (hnear : ∀ x ∈ X, ∀ y, d1 x y ≤ S.L ^ m →
      (y ∈ Y ∧ ∀ μ, y + unit _ μ ∈ Y) ∧ m ≤ D.toDomSeq.sc y ∧ t y ≤ ε ∧
      unitNorm V P (S.spacing m) y ≤ 1 / 32 ∧ unitNorm U A (S.spacing m) y ≤ 1 / 32)
    (hlog : ∀ x ∈ X, ∀ z ∈ X, ∀ γ, IsShortest x z γ → d1 x z ≤ S.L ^ m →
      D.spacingAt x ^ 2 * gradIncrement V F x z γ ≤
        K * ε * ((d1 x z : ℝ) / S.L ^ D.toDomSeq.sc x) ^ β) :
    FieldBounds D₀.toSeqDom (S.toTorus X) m (U.cast D₀.size_eq_N0) β b
      (Form1.cast D₀.size_eq_N0 (AdF1 (fun y ↦ (k y)⁻¹) H)) := by
  have ha := S.spacing_monotone (Nat.zero_le m)
  have h₀ := S.spacing_pos m
  have hL : (1 : ℝ) ≤ S.L := Nat.one_le_cast.mpr S.L_pos
  have hL' := one_pos.trans_le hL
  have hself (x) (hx : x ∈ X) := hnear x hx x (by simp [d1_self])
  refine plainFieldBounds D₀ (le_trans (by positivity) hb) hr ?_ ?_
  · intro x hx
    obtain ⟨⟨hy, hy'⟩, hj, ht, _, hA⟩ := hself x hx
    have h := (hm.relative_to_plain hk (by norm_num : (0 : ℝ) ≤ 16) hu).2 x
      (fun ν ↦ mem_bondsIn.2 ⟨hy, hy' ν⟩)
    have h' := unitNorm_le_expMul (c := AdF1 (fun y ↦ (k y)⁻¹) H) hU ha le_rfl
      (fun μ ↦ (mul_norm_le_unitNorm h₀.le μ).trans hA)
    have h'' := (unitNorm_mono_unit h₀.le (S.spacing_monotone hj)).trans h
    linarith only [h', h'', ht, hb, hε, mul_nonneg hK hε]
  intro x hx z hz γ hγ hd
  have hj := (hself x hx).2.1
  have hi (y) (hy : d1 x y ≤ d1 x z) := hnear x hx y (hy.trans hd)
  have he : S.spacing 0 * d1 x z / S.spacing m = (d1 x z : ℝ) / S.L ^ m := by
    rw [S.spacing_eq_pow_mul m, mul_comm (S.spacing 0), mul_div_mul_right _ _ (S.spacing_pos 0).ne']
  have hle : S.spacing 0 * d1 x z / S.spacing m ≤ 1 := by
    rw [he]
    exact (div_le_one (by positivity)).2 (by exact_mod_cast hd)
  let ω := ((d1 x z : ℝ) / S.L ^ m) ^ β
  have hω : S.spacing 0 * d1 x z / S.spacing m ≤ ω := by
    rw [he] at hle ⊢
    exact Real.self_le_rpow_of_le_one (by positivity) hle hβ
  have hlog' : S.spacing m ^ 2 * gradIncrement V F x z γ ≤ K * ε * ω := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le (S.spacing_monotone hj) 2)
      gradIncrement_nonneg).trans ((hlog x hx z hz γ hγ hd).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_right₀ hL hj))
      hβ₀) (mul_nonneg hK hε)
  refine (plainFrame_increment hU hV ha hγ (fun y hy ↦ (hi y hy).1) hp hk hw hu
    (fun y hy ↦ (hi y hy).2.2.2.1) (fun y hy ↦ (hi y hy).2.2.2.2) hm hf
    (fun y hy ↦ ⟨S.spacing_monotone (hi y hy).2.1, (hi y hy).2.2.1⟩)
    hω ((div_le_one h₀).1 hle)).trans ?_
  have hw₀ : 0 ≤ ω := by unfold ω; positivity
  change _ ≤ b * ω
  linarith only [hlog', mul_le_mul_of_nonneg_right hb hw₀]

open Lattices WalkFamilies SequenceIndex RetainedVariational GaugeGroup WalkLocal AverageHolo

/-- A common chart with the row decay of `lem:chain-far` gives the smooth
move and the scaled Hölder bound of the field in the plain frame, on
the reading set of `lem:kept-pieces`. -/
theorem IsComparisonMap.plainFrame_of_row_decay [NeZero R] (hG : G.LieInput)
    {e₀ R₀ : ℕ} {he₀ : e₀ ≤ S.mT} [NeZero R₀] (D₀ : DomainSeq S e₀ he₀ R₀)
    {e₁ R₁ : ℕ} {he₁ : e₁ ≤ S.mT} [NeZero R₁] {D₁ : DomainSeq S e₁ he₁ R₁}
    {V₀ : GField G S.size} {δ C C' s : ℝ}
    {B : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Config N S.size}
    {J : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size}
    {u : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
      Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : IsComparisonMap D Y V₀ δ C C' s B J u)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hRM : 5 * S.L ≤ R * S.L ^ e)
    (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {b₁ b₂ : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hb₁ : b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hb₂ : b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s)
    (hD : ∀ i, D.Ω i ⊆ D₁.Ω i) {T : Finset (Site S.size)}
    {η M : ℝ} (hη : 0 ≤ η) (hηδ : η ≤ δ) (hM : 0 ≤ M)
    (hrow : ∀ c : LBond D.toSeqDom, ∀ t : ℝ,
      (∀ v ∈ T, t ≤ D₁.siteDist ((S.cells c.scale c.2.1).centre (D.lbondSite c)) v) →
        ‖b₂ c - b₁ c‖ ≤ M * Real.exp (-(η * t)))
    {d : Site S.size → ℝ} (hd : ∀ x ∈ Y, ∀ v ∈ T, d x ≤ D₁.siteDist x v)
    (hU : IsGField G U) (hk : EqOnBondsIn Y (B b₁) ((expMul (S.spacing 0 : ℂ) A U).gauge k))
    (hu : ∀ y ∈ Y, ∀ Q, ‖Ad (k y)⁻¹ Q‖ ≤ 16 * ‖Q‖)
    (hg : ∀ x ∈ X, HasSmallGauge G (S.spacing 0) V₀.toConfig x (S.L ^ D.toDomSeq.sc x))
    (hr : ∀ x ∈ X, 16 * S.L ^ D.toDomSeq.sc x ≤ S.size)
    {m : ℕ} {β ε b : ℝ} (hβ : 0 < β) (hb : β < 1) (hrm : 4 * S.L ^ m < S.size)
    (hε : 0 < ε) (hsmall : ε < 1 / 256)
    (hnum : (32 * (120 * InteriorSchauder.CI β + 240) + 400) * ε ≤ b)
    (hs : (S.L : ℝ) ^ 3 * (8 * C * summationC1 S.L (1 / 2) (δ / 2) * s) ≤ 1 / 256)
    (hs' : (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s)) ≤ 1 / 256)
    (hdec : ∀ x ∈ X, (S.L : ℝ) ^ 3 * (4 * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) *
      (M * Real.exp (-(η / 2 * (d x - 16 * S.L - 2))))))) ≤ ε) :
    let t := fun y ↦ 20 * ((1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) *
      (M * Real.exp η * Real.exp (-(η / 2 * d y))))))
    let H := DomainSeq.relativeForm S Y (J b₁) (J b₂) (u b₁)
    (∀ x ∈ X, ∀ y, d1 x y ≤ S.L ^ m →
      (y ∈ Y ∧ ∀ μ, y + unit _ μ ∈ Y) ∧ m ≤ D.toDomSeq.sc y ∧ t y ≤ ε ∧
      unitNorm U A (S.spacing m) y ≤ 1 / 32) →
    D.IsSmoothLayerMove G Y (B b₁) t H (fun y ↦ u b₂ y * (u b₁ y)⁻¹) (B b₂) ∧
    FieldBounds D₀.toSeqDom (S.toTorus X) m (U.cast D₀.size_eq_N0) β b
      (Form1.cast D₀.size_eq_N0 (AdF1 (fun y ↦ (k y)⁻¹) H)) := by
  intro t H hnear
  have hL : S.L ≤ R * S.L ^ e := by omega
  have hs₀ := (norm_nonneg _).trans hb₁.2
  have hm := h.relative_of_row_decay hG hδ hC hC' hL hr1 hs₀ hs' hb₁ hb₂ hD hη hηδ hM hrow hd
  have h₁ := h.isSmoothLayerMove hδ hC hC' hL hr1 hs₀ hb₁
  have hp : EqOnBondsIn Y (B b₁)
      ((expMul (S.spacing 0 : ℂ) (J b₁) V₀.toConfig).gauge (u b₁)) := by
    have he : expMul (S.spacing 0 : ℂ) (J b₁) V₀.toConfig =
        moveC V₀.toConfig ((S.spacing 0 : ℂ) • J b₁) := by
      funext μ y
      rw [expMul, moveC, Pi.smul_apply, Pi.smul_apply, smul_smul]
    rw [he]
    exact h₁.eq_gauge_moveC
  refine ⟨hm, plainFrame_fieldBounds D₀ hb.le hβ.le hε.le
    (by have := InteriorSchauder.CI_nonneg hβ hb; positivity) hnum hrm hU
    (GField.isGField_toConfig V₀) hp hk (fun y hy ↦ norm_Ad_le_two_of_near
      ((h₁.norm_gauge_sub_one_le hy).trans (hs'.trans (by norm_num)))) hu hm
    (F := movedForm (S.spacing 0) (J b₂) (-(J b₁))) ?_ ?_ ?_⟩
  · intro y hy μ
    simp only [H, DomainSeq.relativeForm, ite_eq_left hy]
  · intro x hx y hy
    obtain ⟨hst, hj, ht, ha⟩ := hnear x hx y hy
    refine ⟨hst, hj, ht, ?_, ha⟩
    have hsize := (h.isMove b₁ hb₁).size_le_of_rowGrowthLE hδ hC hL hr1 (x := y) hs₀
      (fun c ↦ ((norm_le_pi_norm b₁ c).trans hb₁.2).trans
        (le_mul_of_one_le_right hs₀
          (Real.one_le_exp (mul_nonneg (by positivity) (D.siteDist_nonneg _ _)))))
    have h₀ := (unitNorm_mono_unit (S.spacing_pos m).le (S.spacing_monotone hj)).trans
      ((unitNorm_le_comparisonFieldSize V₀ (J b₁) (S.spacing_pos _).le y).trans hsize)
    exact h₀.trans ((le_mul_of_one_le_left
      ((unitNorm_nonneg (S.spacing_pos _).le).trans h₀)
      (one_le_pow₀ (Nat.one_le_cast.mpr S.L_pos))).trans (hs.trans (by norm_num)))
  · intro x hx z _ γ hγ hz
    obtain ⟨⟨hy, -⟩, hj, -⟩ := hnear x hx x (by simp [d1_self])
    exact h.plainLog_decay hδ hC hRM hr1 hb₁ hb₂ hD hηδ hM hrow (hd x hy) (hg x hx)
      (hr x hx) hβ hb hs hε hsmall (hdec x hx) (hz.trans (Nat.pow_le_pow_right S.L_pos hj)) hγ

end CoreLean.WilsonLoop

end
