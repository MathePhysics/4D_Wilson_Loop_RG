module

public import CoreLean.WilsonLoop.Core.ComplexAverageUnitary
public import CoreLean.WilsonLoop.Core.LabelConfigRealPair
public import CoreLean.WilsonLoop.Core.OperationBoxPair

/-!
# The boxes at a real pair of an argument

Core, `def:box-pair`, `def:label-data`(i), and the remark after `def:chain-pair`: at a pair with values in `G` the averages in a treated component and the reference field of its box have values in `G`.

* `HasSupportMovedMinimiser.exists_boxPairReferenceAt_mem_carrier`: **the reference field of a box at averages with values in `G`** near those at which the centre of the box is formed.
* `forSmall_boxReference_mem_carrier`: **this holds at the real pairs of an argument**, at small couplings.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The reference field of a box at real averages has values in `G`** (Core, `def:box-pair`, with the remark after `def:chain-pair`). Let the centre of the box of a small old component `X` be formed at `V`, with plaquettes of at most `ε`, and let `W` be on the bonds outside the box a move of `V` by at most `ε`
with values in `G`. Then the reference field at `W` is that of a gauge field with plaquettes of at most `5ε`, so that it has values in `G` on the bonds of `𝐁₀`. -/
theorem HasSupportMovedMinimiser.exists_boxPairReferenceAt_mem_carrier {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ} (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄) :
    ∃ d : ℝ, 0 < d ∧ ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) {ε : ℝ}, 0 < ε →
      (C.M : ℝ) ^ 16 * ε ≤ d → (C.M : ℝ) ^ 5 * C.R n * ε ≤ d → C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ d → ∀ {V : GField G (C.cellNum n)}, C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V → ∀ (R : SignedPerm (Fin 4)) {W : Config N (C.cellNum n)},
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε W → (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), W b.1 b.2 ∈ G.carrier) →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) W i b.1 b.2 ∈ G.carrier := by
  classical
  obtain ⟨e₁, x₁, he₁, -, -, hx₁, Hmove⟩ := hS.exists_pairBoxConfig_move_eq hL28 hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨e₂, C₀, he₂, -, -, Hlast⟩ := hS.exists_lastStageFields hL28 hK hMc hc hb
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (min e₁ e₂) (min x₁ (1 / 2)) := ⟨_, rfl⟩
  have hd₁ : d ≤ e₁ := by rw [hd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ e₂ := by rw [hd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hd₃ : d ≤ x₁ := by rw [hd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hd₄ : d ≤ 1 / 2 := by rw [hd]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, by rw [hd]; exact lt_min (lt_min he₁ he₂) (lt_min hx₁ (by norm_num)), fun {C} hL {𝔫} h𝔫 h𝔱 {n ℓ P X} hX {ε} hε h16 h5 h7 {V} hV R {W} hW hWG i hi b hbB ↦ ?_⟩
  have hM : (1 : ℝ) ≤ C₂₄ * (C.M : ℝ) ^ 7 := one_le_mul_of_one_le_of_one_le hC₂₄ (one_le_pow₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')))
  have hε₂ : ε ≤ 1 / 2 := (le_mul_of_one_le_left hε.le hM).trans (h7.trans hd₄)
  -- the averages as a gauge field
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : GField G (C.cellNum n), ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), W b.1 b.2 = (V₁ b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :=
    ⟨fun μ y ↦ if h : W μ y ∈ G.carrier then ⟨W μ y, h⟩ else 1, fun b hb ↦ by beta_reduce; rw [dite_eq_left (hWG b hb)]⟩
  have hVV₁ : G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε V₁.toConfig := fun b hb ↦ by
    obtain ⟨A, hA, hAε, e⟩ := hW b hb
    exact ⟨A, hA, hAε, (hV₁ b hb).symm.trans e⟩
  obtain ⟨𝔠, h𝔠, hreal, h𝔠V⟩ := Label.exists_outerCoordinates_of_isMoveOn (hG := hG) hε.le (hε₂.trans_lt (by linarith only [Real.log_two_gt_d9])) hVV₁
  obtain ⟨V', hV', hplaq, -, href⟩ := Hmove hL h𝔫 h𝔱 hX hε (h16.trans hd₁) (h5.trans hd₁) (h7.trans hd₃) hV R h𝔠 hreal
  have hUV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X), W b.1 b.2 = 𝔠.move V b.1 b.2 := fun b hb ↦ (hV₁ b hb).trans (h𝔠V b hb).symm
  have q₁ : ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) W i b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) (𝔠.move V) i b.1 b.2 := hX.boxPairReferenceAt_apply_congr hL hUV (hi := hi) (.inr hbB)
  have q₂ : ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) (𝔠.move V) i b.1 b.2 =
      ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ (5 * ε) V') V'.toConfig i b.1 b.2 := congrFun₂ (congrFun href i) b.1 b.2
  have h₁₆ : (C.M : ℝ) ^ 16 * (5 * ε) ≤ 5 * e₂ := by linarith only [h16, hd₂]
  have h₅ : (C.M : ℝ) ^ 5 * C.R n * (5 * ε) ≤ 5 * e₂ := by linarith only [h5, hd₂]
  rw [q₁, q₂, (Hlast C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX (5 * ε) (by positivity) h₁₆ h₅ V' hplaq R).1 i hi b hbB]
  exact SetLike.coe_mem _

/-- **The averages and the reference fields of the boxes at a real pair of an argument have values in `G`** (Core, `def:box-pair`, `def:label-data`(i), with the remark after `def:chain-pair`): for a large block size `M_c`, for constants `C_b` above a number of the constants before them, and for small couplings, in the treated components of the domain of the pair. -/
theorem forSmall_boxReference_mem_carrier [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ (m₀ : ℕ) (Cr : OperationConstants G B → ℝ), ∀ K : OperationConstants G B, m₀ ≤ K.eMc → ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
        (q : PairSize) (p : PairData S.Φ.D₀.toSeqDom N) (Fp : BaseForms N S.Φ.D₀.toSeqDom), S.IsMember q Cb 𝒟 Yp fc p Fp → (∀ μ y, p.Ub μ y ∈ G.carrier) → ∀ X, ∀ hX : X ∈ S.ξ.treated, X ⊆ Yp →
        (∀ b ∈ C.bondsWithin n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X), C.IsAverageDefined n S.t.1.label.ord_le (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) b ∧ C.complexAverages (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) n b.1 b.2 ∈ G.carrier) ∧
        ∀ i (hi : i ≤ C.k), ∀ b ∈ (S.A.h𝒳 X hX).boxBonds S.A.hL i hi, S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) n) i b.1 b.2 ∈ G.carrier := by
  have hL : 28 ≤ B.L := B.hL
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le hL
  obtain ⟨Cr, Hav⟩ := forSmall_boxAverages B
  refine ⟨B.Kₘ.eM₁ + B.Kₘ.R₂ + 1, fun K ↦ max (Cr K) 1, fun K hm Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hCb₁ : 1 ≤ Cb := (le_max_right _ _).trans hCb
  have hCb₀ : 0 < Cb := one_pos.trans_le hCb₁
  have hf₀ : 0 < f := one_pos.trans_le hf
  -- the constants of the boxes
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := by
    have e₁ : B.Kₘ.R₂ ≤ B.L ^ B.Kₘ.R₂ := (Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le hL)).le
    calc B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right hL₀ hm
  have hMc' : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := B.Kₘ.R₂_mul_M₁_le_pow ((Nat.le_succ _).trans hm)
  obtain ⟨c₁₀, C₁₄, hgen⟩ : ∃ c₁₀ C₁₄ : ℝ, B.Kₘ.IsBoxGeneralConstants B.hr B.hG K.eMc K.c₉ K.B₈ c₁₀ C₁₄ := box_general (G := G) B.hr B.hG B.Kₘ B.hKₘ K.eMc hMc' K.hfree
  obtain ⟨d', c₁₄, C₂₄, hd', -, hc₁₄, hC₂₄, hbox⟩ : ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧ B.Kₘ.IsBoxPairConstants B.hr B.hG B.Kd K.eMc K.c₉ K.B₈ c₁₀' c₁₄ C₂₄ := B.moved.exists_boxPairProperty hL B.hKₘ hMc K.hfree hgen
  obtain ⟨m, hm₀, Href⟩ := B.moved.exists_boxPairReferenceAt_mem_carrier hL B.hKₘ hMc K.hfree hgen hd' hc₁₄ hC₂₄ hbox
  have hC₂₄₀ : 0 < C₂₄ := one_pos.trans_le hC₂₄
  -- the smallness of the couplings
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = M ^ 16 * Cb + M ^ 5 * Cb + C₂₄ * M ^ 7 * Cb := ⟨_, rfl⟩
  have hq₁ : 0 < M ^ 16 * Cb := by positivity
  have hq₂ : 0 < M ^ 5 * Cb := by positivity
  have hq₃ : 0 < C₂₄ * M ^ 7 * Cb := by positivity
  have hQ₀ : 0 < Q := by linarith only [hQ, hq₁, hq₂, hq₃]
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine (((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).and (forSmall_width_mul_radius T hL₀ hτ)).and (Hav K Cb ((le_max_left _ _).trans hCb) T f c ϖ hf hϖ h₁ h₂ h₃)).mono fun a C hnum n S 𝒟 Yp fc q p Fp hA hpG X hX hXY ↦ ?_
  obtain ⟨⟨⟨hpos, hsm, -, -, -⟩, hwid⟩, hav⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hρ₁ : S.Φ.ρ.ρ₁ n ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.2
  have hρ₁n : 0 < S.Φ.ρ.ρ₁ n := by
    rw [S.hρ]
    exact div_pos (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2 hf₀
  have hRρ : (C.R n : ℝ) * S.Φ.ρ.ρ₁ n ≤ m / Q := by
    rw [S.hρ]
    change (C.R n : ℝ) * (a.α₁ (min n C.k) / f) ≤ m / Q
    rw [min_eq_left hn, ← mul_div_assoc]
    exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) (hpos n hn).2.2.2.2.2.le) hf).trans (hwid S.hCL n hn)
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  have hset : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := by
    have hu : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
      rw [S.h𝔫]
      exact S.hmin.usesMinimiserConstants B.hr B.hG
    exact { hu with isMinimalOrbit := B.hKₘ, R₂_mul_M₁_le := by rw [S.hCL]; exact hMc', eMc_le_eM₂ := S.heMc }
  obtain ⟨hdef, Hmv⟩ := hav n S 𝒟 Yp fc q p Fp hA
  obtain ⟨V, hV, hz, hmv⟩ := Hmv X hX hXY
  -- the averages are unitary and lie in `G^c`
  have hWG (b : Fin 4 × Site (C.cellNum n)) (hb : b ∈ C.bondsWithin n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X)) : C.complexAverages (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) n b.1 b.2 ∈ G.carrier := by
    refine GaugeGroup.mem_carrier_of_mem_sup_of_mem_unitaryGroup (hdef.average_mem X hX hXY b hb) ?_
    rw [Scales.complexAverages_of_le _ S.t.1.label.ord_le]
    refine (hdef.isAverageDefined X hX hXY b hb).mem_unitaryGroup fun b' _ ↦ ?_
    rw [Config.cast_apply_eq]
    exact G.unitary _ (hpG _ _)
  refine ⟨fun b hb ↦ ⟨hdef.isAverageDefined X hX hXY b hb, hWG b hb⟩, ?_⟩
  have h16 : (C.M : ℝ) ^ 16 * (Cb * S.Φ.ρ.ρ₁ n) ≤ m := by
    rw [hCM, ← mul_assoc]
    exact hle hρ₁ hq₁.le (by linarith only [hQ, hq₂, hq₃])
  have h5 : (C.M : ℝ) ^ 5 * C.R n * (Cb * S.Φ.ρ.ρ₁ n) ≤ m := by
    rw [hCM, show M ^ 5 * (C.R n : ℝ) * (Cb * S.Φ.ρ.ρ₁ n) = M ^ 5 * Cb * ((C.R n : ℝ) * S.Φ.ρ.ρ₁ n) by ring]
    exact hle hRρ hq₂.le (by linarith only [hQ, hq₁, hq₃])
  have h7 : C₂₄ * (C.M : ℝ) ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ≤ m := by
    rw [hCM, ← mul_assoc]
    exact hle hρ₁ hq₃.le (by linarith only [hQ, hq₁, hq₂])
  rw [hz, S.hsize.2]
  exact Href S.A.hL hset h𝔱 (S.A.h𝒳 X hX) (mul_pos hCb₀ hρ₁n) h16 h5 h7 hV (S.A.R X) (hmv.mono (fun b hb ↦ (mem_sdiff.1 hb).1) le_rfl) fun b hb ↦ hWG b (mem_sdiff.1 hb).1

end CoreLean.WilsonLoop

end
