module

public import CoreLean.WilsonLoop.Core.DomainFirstField
public import CoreLean.WilsonLoop.Core.ExplicitPairRep
public import CoreLean.WilsonLoop.Core.FirstFieldBounds
public import CoreLean.WilsonLoop.Core.LayerRegularFields
public import CoreLean.WilsonLoop.Core.OperationMember
public import CoreLean.WilsonLoop.Core.OperationFlowBase
public import CoreLean.WilsonLoop.Core.OperationPairMove
public import CoreLean.WilsonLoop.Core.OperationPieceGeometry
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.ParameterFamiliesShrink
public import CoreLean.WilsonLoop.Core.StepRelativeRate

/-!
# The first field of the chain of an operation

Core, `prop:membership-operation` (its first field), `prop:parameter-field`(iii), (vii): for a pair of an argument of an operation the field `𝐇₃` is defined, with a small constraint field, in the frame of the pair.

* `OperationSetting.firstFrame`: the frame of a pair on the domain of the argument.
* `forSmall_firstField`: the clauses `first` and `first_small` of `Label.AreSmallOld.IsDomainDefined` for small couplings.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The width of the collars against the radius of the forms**: for small couplings `R_jα_{1,j}` is at most `τ` (Core, `def:admissible`: `R_j ≤ Lℓ_j^r`, and the radius is `ĝ_j` times a power of `ℓ_j`). -/
theorem forSmall_width_mul_radius (T : ThresholdData) {L : ℕ} (hL : 0 < L) {τ : ℝ} (hτ : 0 < τ) : ForSmall T fun a C ↦ C.L = L → ∀ j ≤ C.k, (C.R j : ℝ) * a.α₁ j ≤ τ := by
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hC₁ : 0 < T.Cα₁ := T.Cα₁_pos
  obtain ⟨γ₅, hγ₅, hγ₁, H⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (1 : ℝ)).and (eventually_radius_le (T.r + T.q₁) (div_pos hτ (mul_pos hL₀ hC₁))))
  refine ⟨γ₅, hγ₅, hγ₁, fun γ hγ hγ5 {s C} hs hCL j hj ↦ ?_⟩
  have hx : 0 < s.ĝ j := hs.ĝ_pos j hj
  obtain ⟨h₁, h₂⟩ := H (s.ĝ j) hx ((hs.ĝ_le j hj).trans hγ5)
  have hR : (C.R j : ℝ) ≤ C.L * logInv (s.ĝ j) ^ T.r := hs.R_le hj h₁
  have hα : s.α₁ j = T.Cα₁ * s.ĝ j * logInv (s.ĝ j) ^ T.q₁ := hs.α₁_eq j hj
  have hℓ : 0 < logInv (s.ĝ j) := one_pos.trans_le h₁
  rw [← eq_exp_logInv hx] at h₂
  rw [hCL] at hR
  calc (C.R j : ℝ) * s.α₁ j ≤ L * logInv (s.ĝ j) ^ T.r * s.α₁ j := mul_le_mul_of_nonneg_right hR (by rw [hα]; exact mul_nonneg (mul_nonneg hC₁.le hx.le) (Real.rpow_nonneg hℓ.le _))
    _ = L * T.Cα₁ * (s.ĝ j * logInv (s.ĝ j) ^ (T.r + T.q₁)) := by rw [hα, Real.rpow_add hℓ]; ring
    _ ≤ τ := (le_div_iff₀' (mul_pos hL₀ hC₁)).1 h₂

/-- **The frame of a pair on the domain of an argument** (Core, `def:chain-entries`): the pair with the forms of its second entry, which are read on `Y ∩ (W ∪ 𝒵)`. -/
def OperationSetting.firstFrame (S : OperationSetting G K T f c ϖ a C n) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (p : PairData S.Φ.D₀.toSeqDom N) (F : BaseForms N S.Φ.D₀.toSeqDom) : PairFrame N C.size :=
  (PairData.onBonds S.Φ.D₀ p ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated))).frameOver (C.spacing 0 : ℂ) (BaseForms.secondForms S.Φ.D₀ F) ((C.pi n S.t.1.label.ord_le).unionSites (shrink 1 Yp)) (p.Ub.cast S.Φ.D₀.size_eq_N0.symm)

/-- The configuration of the pair on the lattice of the label is that of `PairData.onBonds` on the bonds of the domain. -/
theorem PairData.eqOnBondsIn_onBonds {R₀ : ℕ} [NeZero R₀] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (p : PairData D₀.toSeqDom N) (Y : Finset (Site C.size)) : EqOnBondsIn Y (p.Ub.cast D₀.size_eq_N0.symm) (PairData.onBonds D₀ p Y).toConfig := fun b hb ↦ by
  rw [PairData.toConfig_onBonds D₀ p hb, Config.cast_apply_eq]

/-- **The frame describes the pair** (Core, `def:chain-entries`): its configuration is that of the pair, and its second entry is that of the pair at the interior bonds of the cubes which touch no cube outside of `Yp`. -/
theorem OperationSetting.pair_firstFrame (S : OperationSetting G K T f c ϖ a C n) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (p : PairData S.Φ.D₀.toSeqDom N) (F : BaseForms N S.Φ.D₀.toSeqDom) :
    p.Ub = (S.firstFrame Yp p F).pairConfig.cast S.Φ.D₀.size_eq_N0 ∧ ∀ b ∈ innerBondsIn ((C.pi n S.t.1.label.ord_le).unionSites (shrink 1 Yp) ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)), p.J b.1 (b.2.cast S.Φ.D₀.size_eq_N0) = (S.firstFrame Yp p F).pairEntry (C.spacing 0 : ℂ) b.1 b.2 := by
  have hsub : (C.pi n S.t.1.label.ord_le).unionSites (shrink 1 Yp) ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) ⊆ ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)) := inter_subset_inter_right (CubeGrid.unionSites_mono (Cubes.shrink_subset 1 Yp))
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rw [OperationSetting.firstFrame, PairOn.pairConfig_frameOver, Config.cast_cast, Config.cast_rfl]
  · rw [OperationSetting.firstFrame, PairOn.pairEntry_frameOver _ _ _ inter_subset_left ((PairData.eqOnBondsIn_onBonds S.Φ.D₀ p ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated))).mono hsub) hb]
    exact (PairData.toForm_onBonds S.Φ.D₀ p (innerBondsIn_mono hsub hb)).symm

/-- **The numbers of the block size beat a fixed power** (Core, `eq:boundary-constants`): `A e^{-δM}M^7 ≤ b` for `M` large. -/
theorem exists_forall_mul_exp_le (A : ℝ) {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → A * Real.exp (-(δ * M)) * M ^ 7 ≤ b := by
  have h₁ : Tendsto (fun M : ℝ ↦ A / δ ^ 7 * ((δ * M) ^ 7 * Real.exp (-(δ * M)))) atTop (𝓝 (A / δ ^ 7 * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp (tendsto_id.const_mul_atTop hδ)).const_mul (A / δ ^ 7)
  rw [mul_zero] at h₁
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h₁.eventually (eventually_le_nhds hb))
  refine ⟨M₀, fun M hM ↦ le_trans (le_of_eq ?_) (hM₀ M hM)⟩
  field_simp

/-- **The first field over the pairs of an argument** (Core, `prop:membership-operation`, its first field; `prop:parameter-field`(iii), (vii), `lem:boundary-field-first`): for small couplings the field `𝐇₃` is defined in the frame of every pair of the argument with the radii `θρ` or `ρ⁺`, for all parameters of the pieces, and its constraint field is
small for every factor up to `b₀`. The field has its values in `𝔤^c`, on every bond it is at most a multiple of `ρ_{1,n}/a₀`, with a factor which depends on the numbers before `C₂₈` and `C_ς` only, and near the boundary of `Y₃` it satisfies `eq:boundary-field-condition` with the constant `c_∂`. The families of the operators have the Hölder exponent `1/2`, which is that of the pairs (Core, `β_d`).
The numbers `A₀` are those of `lem:argument-admissible`(ii). The constant `C_b` is chosen before the block size `M`, which is large against it (Core, `eq:boundary-constants`). -/
theorem forSmall_firstField [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) (b₀ : OperationConstants G B → ℝ) :
    ∃ (w₀ : ℕ) (e₀ : OperationConstants G B → ℝ → ℕ) (Cr : OperationConstants G B → ℝ) (Ch : OperationConstants G B → ℝ → ℝ), ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → e₀ K.sizeFree Cb ≤ K.e →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ K.Cρ * T.Cα₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
          (q : PairSize) (p : PairData S.Φ.D₀.toSeqDom N) (Fp : BaseForms N S.Φ.D₀.toSeqDom), S.IsMember q Cb 𝒟 Yp fc p Fp →
          ∀ D ∈ 𝒟, ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
            (∀ b : ℝ, 1 ≤ b → b ≤ b₀ K →
              newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsCubeFieldDefined S.A.E.new.shrink (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D s).s₃ (S.firstFrame Yp p Fp) (shrink 1 D.Y) ∧
              newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsSmallCubeData S.A.E.new (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D s).s₃ (S.firstFrame Yp p Fp) b
                (S.A.h𝒳.firstFieldRows S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre.box S.A.E.eW_le_eM (S.firstFrame Yp p Fp).pairConfig)) ∧
            (∀ (μ : Fin 4) (x : Site C.size), (S.A.h𝒳.domainFirstField S.A.hL S.A.𝔫 S.A.R S.A.size D S.A.centre S.A.E (S.firstFrame Yp p Fp) (pieceParameters D s)) μ x ∈ G.lieC ∧ C.spacing 0 * ‖(S.A.h𝒳.domainFirstField S.A.hL S.A.𝔫 S.A.R S.A.size D S.A.centre S.A.E (S.firstFrame Yp p Fp) (pieceParameters D s)) μ x‖ ≤ Ch K.sourceFree Cb * S.Φ.ρ.ρ₁ n) ∧
            ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).plusSites, x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
              unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (S.A.h𝒳.domainFirstField S.A.hL S.A.𝔫 S.A.R S.A.size D S.A.centre S.A.E (S.firstFrame Yp p Fp) (pieceParameters D s)) ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D.spacingAt x) x +
                (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (S.A.h𝒳.domainFirstField S.A.hL S.A.𝔫 S.A.R S.A.size D S.A.centre S.A.E (S.firstFrame Yp p Fp) (pieceParameters D s)) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have HK (K : OperationConstants G B) := K.hfree.exists_domainFirstField (hr := B.hr) (hG := B.hG) hA₀
  choose c₁ hc₁ C₃ hC₃ C₃₆ hC₃₆ H using HK
  have HS (K : OperationConstants G B) : ∃ c > (0 : ℝ), ∀ t α γ₀ : ℝ, t ≤ c → α ≤ c → γ₀ ≤ c →
      A₀.IsSmall B.L (200 * B.L) K.Wc.w (min K.Wc.cE (1 / 48)) K.γw t α γ₀ ∧ A₀.IsSmall B.L (200 * B.L) K.Wc.w (min K.Wc.cE (1 / 256)) (K.γw / 16) t α γ₀ := by
    obtain ⟨d₁, hd₁, h₁⟩ := A₀.exists_isSmall hL₀ (200 * B.L) K.Wc.w (lt_min K.Wc.cE_pos (by norm_num : (0 : ℝ) < 1 / 48)) K.hγw
    obtain ⟨d₂, hd₂, h₂⟩ := A₀.exists_isSmall hL₀ (200 * B.L) K.Wc.w (lt_min K.Wc.cE_pos (by norm_num : (0 : ℝ) < 1 / 256)) (div_pos K.hγw (by norm_num : (0 : ℝ) < 16))
    exact ⟨min d₁ d₂, lt_min hd₁ hd₂, fun t α γ₀ ht hα hγ ↦ ⟨h₁ t α γ₀ (ht.trans (min_le_left _ _)) (hα.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)),
      h₂ t α γ₀ (ht.trans (min_le_right _ _)) (hα.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _))⟩⟩
  choose c₂ hc₂ H₂ using HS
  -- the block size against the boundary field
  have HM (K : OperationConstants G B) (Cb : ℝ) := exists_forall_mul_exp_le (C₃₆ K K.Wc.C₁₉ (K.Wc.δ / 4) * Real.exp (112 * K.κ₁) * Cb * K.Cρ) (δ := K.Wc.δ / 4 / 2) (b := K.cb) (by linarith only [K.Wc.δ_pos]) K.hcb
  choose M₀ hM₀' using HM
  refine ⟨A₀.m₁ + 4, fun K Cb ↦ max ⌈16 / K.Wc.δ⌉₊ ⌈M₀ K Cb⌉₊, fun K ↦ max (2 * K.Cα) (2 * C₃ K), fun K Cb ↦ K.Wc.C₁₉ * (8 * summationC1 B.L (1 / 2) (K.Wc.δ / 4 / 2)) * (Real.exp (112 * K.κ₁) * (6400 * K.B₈ * ((B.L : ℝ) ^ K.e) ^ 7 * Cb)), fun K hW Cb hCb he' T f c ϖ hf hϖ h₁ h₂ h₃ h₄' ↦ ?_⟩
  have he : ⌈16 / K.Wc.δ⌉₊ ≤ K.e := (le_max_left _ _).trans he'
  have hCbα : 2 * K.Cα ≤ Cb := (le_max_left _ _).trans hCb
  have hCb₃ : 2 * C₃ K.sizeFree ≤ Cb := (le_max_right _ _).trans hCb
  have hCb₀ : 0 < Cb := by linarith only [hCbα, K.hCα]
  have hf₀ : 0 < f := one_pos.trans_le hf
  obtain ⟨bm, hbm⟩ : ∃ bm : ℝ, bm = max (b₀ K) 1 := ⟨_, rfl⟩
  have hbm₁ : 1 ≤ bm := hbm ▸ le_max_right _ _
  have hbm₀ : 0 ≤ bm := zero_le_one.trans hbm₁
  -- the numbers
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min (c₁ K.sizeFree) (c₂ K)) (min (1 / 2) (min K.Wc.c₁₂ (regAvgSmallConst G B.r B.L))) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm ▸ lt_min (lt_min (hc₁ K.sizeFree) (hc₂ K)) (lt_min one_half_pos (lt_min K.Wc.c₁₂_pos (regAvgSmallConst_pos G B.hr.pos hL₀)))
  have hm₁ : m ≤ c₁ K.sizeFree := hm ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hm₂ : m ≤ c₂ K := hm ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hm₃ : 2 * m ≤ 1 := by
    have h : m ≤ 1 / 2 := hm ▸ (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  have hm₄ : m ≤ K.Wc.c₁₂ := hm ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm₅ : m ≤ regAvgSmallConst G B.r B.L := hm ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK₀ : 0 ≤ K.Kreg := zero_le_one.trans K.hKreg
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = bm * Real.exp (112 * K.κ₁) * (6400 * |K.B₈| * M ^ 7 * Cb) := ⟨_, rfl⟩
  have hΛ₀ : 0 ≤ Λ := by rw [hΛ]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + K.Kreg * ϖ + M ^ 16 * Cb + M ^ 5 * Cb + Λ := ⟨_, rfl⟩
  have hq₁ : 0 ≤ K.Kreg * ϖ := mul_nonneg hK₀ hϖ.le
  have hq₂ : 0 ≤ M ^ 16 * Cb := by positivity
  have hq₃ : 0 ≤ M ^ 5 * Cb := by positivity
  have hQ₀ : 0 < Q := by linarith only [hQ, hq₁, hq₂, hq₃, hΛ₀]
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).and ((forSmall_width_mul_radius T hL₀ hτ).and (forSmall_secondRadius T (by linarith only [h₁]) (by linarith only [h₁, h₂]) (by linarith only [h₂]) h₃))).mono fun a C hnum n S 𝒟 Yp fc q p Fp hA D hD s hs ↦ ?_
  obtain ⟨⟨hpos, hsm, -, -, hR⟩, hwid, -, hrat⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  obtain ⟨P, hP⟩ : ∃ P, P = p := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Fp := ⟨_, rfl⟩
  have hPj := hA.order
  have hXP := hA.set
  have hΩP := hA.domains
  have hUP := hA.gauge
  have hgau := hA.gauges
  have hlay := hA.layerRegular
  have hE := hA.explicit
  have hoff := hA.off
  rw [← hP] at hPj hXP hΩP hUP hgau hlay hoff
  rw [← hP, ← hF] at hE ⊢
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  -- the radii
  have hρ₀ (i : ℕ) : S.Φ.ρ.ρ₀ i ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min i C.k) (min_le_right _ _)).2.2.2.1
  have hρ₁ (i : ℕ) : S.Φ.ρ.ρ₁ i ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.2.le hf).trans (hsm (min i C.k) (min_le_right _ _)).2.2.2.2
  have hρ₁n : 0 < S.Φ.ρ.ρ₁ n := by
    rw [S.hρ]
    exact div_pos (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2 hf₀
  have hRρ : (C.R n : ℝ) * S.Φ.ρ.ρ₁ n ≤ m / Q := by
    rw [S.hρ]
    change (C.R n : ℝ) * (a.α₁ (min n C.k) / f) ≤ m / Q
    rw [min_eq_left hn, ← mul_div_assoc]
    exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) (hpos n hn).2.2.2.2.2.le) hf).trans (hwid S.hCL n hn)
  have hreg (i : ℕ) : S.Φ.ρ.reg i = ϖ * S.Φ.ρ.ρ₀ i := by rw [S.hρ]; rfl
  have hKr : S.Φ.ρ.Kreg = K.Kreg := by rw [S.hρ]; rfl
  have hCα : S.Φ.ρ.Cα = K.Cα := by rw [S.hρ]; rfl
  have hfac {i : ℕ} (hi : i ≤ P.j) : 0 ≤ S.Φ.ρ.factor q P.j i ∧ S.Φ.ρ.factor q P.j i ≤ 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hv.factor_mem q hi).1, (hv.factor_mem q hi).2⟩
  have hfacn {i : ℕ} (hi : i ≤ n) : S.Φ.ρ.factor q n i ≤ 1 := (hv.factor_mem q hi).2
  -- the domains
  have hpst : S.A.IsPieceStage D := (hA.stage D hD).1
  have hDY : D.Y = Yp := (hA.stage D hD).2
  have hg : S.A.IsPieceGeometry := S.isPieceGeometry (hR n hn)
  obtain ⟨-, -, -, hY₃, -, hu₃, hu⟩ := hg.outerStageDomains (D := D) hpst
  subst hDY
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : GField G C.size, U₀ = (S.A.centre.chainOf S.ξ.treated fc).base := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Site C.size), T₀ = (C.pi n S.t.1.label.ord_le).unionSites D.Y ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) := ⟨_, rfl⟩
  rw [← hT₀] at hXP hoff
  have hXT {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (hX : X ∈ S.ξ.treated) (hXY : X ⊆ D.Y) : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ T₀ := by
    rw [hT₀]
    exact subset_inter (CubeGrid.unionSites_mono hXY) fun x hx ↦ mem_union_right _ (Label.mem_treatedRegion.2 ⟨X, hX, hx⟩)
  rw [← hU₀] at hUP hoff
  have hN : 4 * S.Φ.D₀.toSeqDom.L ^ P.j < SequenceAverages.N0 S.Φ.D₀.toSeqDom := by
    rw [hPj]
    exact S.Φ.D₀.size_eq_N0 ▸ C.four_mul_pow_lt_size hn
  -- the pair on the lattice of the label
  have hgf : 0 ≤ S.Φ.ρ.gaugeFactor q := by
    cases q with
    | strict => exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hv.half_le
    | large => exact zero_le_one
  have hbd : (LayerBounds.explicit S.Φ.ρ.ρ₀ S.Φ.ρ.ρ₁ S.Φ.ρ.CJ (S.Φ.ρ.factor q P.j) (S.Φ.ρ.gaugeFactor q)).NonnegUpTo P.j := fun i hi ↦
    ⟨hv.factor_mul_nonneg q hi (hv.ρ₀_nonneg i), div_nonneg (hv.factor_mul_nonneg q hi (hv.ρ₀_nonneg i)) (zero_le_one.trans hv.one_le_CJ),
      mul_nonneg hgf (hv.ρ₀_nonneg i), hv.factor_mul_nonneg q hi (hv.ρ₁_nonneg i)⟩
  have hrep := ExplicitConditions.isLayerPairRep_onBonds S.Φ.D₀ B.hG G.carrier_le_complexified hE hgau hbd hN (funext hΩP) hXP hUP
  rw [hPj] at hrep
  have hform (i : ℕ) (hi : i ≤ n) : (LayerBounds.explicit S.Φ.ρ.ρ₀ S.Φ.ρ.ρ₁ S.Φ.ρ.CJ (S.Φ.ρ.factor q n) (S.Φ.ρ.gaugeFactor q)).form i ≤ m / Q :=
    (mul_le_of_le_one_left (hv.ρ₁_nonneg i) (hfacn hi)).trans (hρ₁ i)
  have hsize (i : ℕ) (hi : i ≤ n) : (LayerBounds.explicit S.Φ.ρ.ρ₀ S.Φ.ρ.ρ₁ S.Φ.ρ.CJ (S.Φ.ρ.factor q n) (S.Φ.ρ.gaugeFactor q)).size i ≤ m / Q :=
    (div_le_self (hv.factor_mul_nonneg q hi (hv.ρ₀_nonneg i)) hv.one_le_CJ).trans ((mul_le_of_le_one_left (hv.ρ₀_nonneg i) (hfacn hi)).trans (hρ₀ i))
  have hQ₁ : m / Q ≤ m := div_le_self hm₀.le (by linarith only [hQ, hq₁, hq₂, hq₃, hΛ₀])
  -- the gauge field is regular
  have hregU : SupportField.restrict T₀ U₀ ∈ regularFields (S.A.h𝒳.chainNewSeq S.A.hL) T₀ B.hG m := by
    refine IsLayerRegular.restrict_mem_regularFields S.Φ.D₀ hlay hXP hΩP hUP (fun i hi ↦ ?_) (fun i hi ↦ hv.factor_mul_nonneg q hi (hv.reg_nonneg i)) fun i hi ↦ ?_
    · rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ]
      exact ite_eq_right (not_le.2 (hPj ▸ hi))
    · rw [hKr, hreg i]
      calc K.Kreg * (S.Φ.ρ.factor q P.j i * (ϖ * S.Φ.ρ.ρ₀ i)) ≤ K.Kreg * (ϖ * S.Φ.ρ.ρ₀ i) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (mul_nonneg hϖ.le (hv.ρ₀_nonneg i)) (hfac hi).2) hK₀
        _ = K.Kreg * ϖ * S.Φ.ρ.ρ₀ i := (mul_assoc _ _ _).symm
        _ ≤ m := hle (hρ₀ i) hq₁ (by linarith only [hQ, hq₂, hq₃, hΛ₀])
  -- the operators admit the argument
  have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
  have hwb : K.Wc.walkBlock * B.L ≤ B.L ^ K.eMc := K.Wc.walkBlock_mul_le hW.blockSize
  have hcm : B.L ^ K.eMc ≤ C.L ^ C.eM := by
    rw [S.hCL]
    exact Nat.pow_le_pow_right hL₀ (S.heMc.trans ((Nat.le_add_right _ 2).trans C.eM₂_add_two_le))
  have hwalk : A₀.IsWalkFor (S.A.h𝒳.chainNewSeq S.A.hL) n (200 * B.L) S.A.E.eW := by
    refine ⟨S.A.E.eW_le_eM, hn, Label.AreSmallOld.chainNewSeq_Ω_succ, hA.torus, ?_, ?_⟩
    · rw [hsup.eW_eq]
      change (20 + 2 * (200 * B.L)) * C.L * C.L ^ K.Wc.w ≤ C.L ^ C.eM
      refine le_trans ?_ ((Nat.le_mul_of_pos_right _ hL₀).trans (hwb.trans hcm))
      rw [S.hCL, LocalisationWalkConstants.walkBlock]
      exact Nat.mul_le_mul_right _ (le_max_left _ _)
    · rw [hsup.eW_eq]
      change 6 * C.L * (21 * C.L) * C.L ^ A₀.m₁ ≤ C.L ^ K.Wc.w
      rw [S.hCL]
      calc 6 * B.L * (21 * B.L) * B.L ^ A₀.m₁ = 126 * (B.L ^ 2 * B.L ^ A₀.m₁) := by ring
        _ ≤ B.L ^ 2 * (B.L ^ 2 * B.L ^ A₀.m₁) := Nat.mul_le_mul_right _ ((by norm_num : 126 ≤ 28 ^ 2).trans (Nat.pow_le_pow_left B.hL 2))
        _ = B.L ^ (A₀.m₁ + 4) := by ring
        _ ≤ B.L ^ K.Wc.w := Nat.pow_le_pow_right hL₀ hW.cutoff
  have hβQ : S.Φ.Q₀.βd = B.βd := S.hβd.symm.trans K.hν.2.2.2.2
  have hadm : A₀.AdmitsArguments (S.A.h𝒳.chainNewSeq S.A.hL) S.A.E.new S.Φ.Q₀.βd m m m := by
    refine ArgumentNumbers.admitsArguments_of_isSupplied (K := A₀) hsup.new hwalk K.hγw (hβQ ▸ hβ.ge) (hβQ ▸ B.hβd.2) hm₀.le hm₀.le ?_
    rw [show C.toScales.L = B.L from S.hCL, hsup.eW_eq]
    exact (H₂ K m m m hm₂ hm₂ hm₂).1
  have hadms : A₀.AdmitsArguments (S.A.h𝒳.chainNewSeq S.A.hL) S.A.E.new.shrink S.Φ.Q₀.βd m m m := by
    refine ArgumentNumbers.admitsArguments_shrink (K := A₀) hsup.new hwalk K.hγw (hβQ ▸ hβ.ge) (hβQ ▸ B.hβd.2) hm₀.le hm₀.le ?_
    rw [show C.toScales.L = B.L from S.hCL, hsup.eW_eq]
    exact (H₂ K m m m hm₂ hm₂ hm₂).2
  have hC₁₉ : 0 ≤ S.A.E.new.C₁₉ := by rw [hsup.new.C₁₉_eq]; exact K.Wc.C₁₉_nonneg
  have hθ : 2 ≤ S.A.E.new.θ / 2 * C.M := by
    rw [hsup.new.θ_eq, hCM]
    have h₄ : 16 / K.Wc.δ ≤ M := by
      have h₅ : (K.e : ℝ) ≤ M := by rw [hM]; exact_mod_cast (Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le B.hL)).le
      exact (Nat.le_ceil _).trans ((Nat.cast_le.2 he).trans h₅)
    have h₆ : 16 ≤ M * K.Wc.δ := (div_le_iff₀ K.Wc.δ_pos).1 h₄
    linarith only [h₆]
  -- the boxes
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Cb * S.Φ.ρ.ρ₁ n := ⟨_, rfl⟩
  have hε₀ : 0 < ε := hε ▸ mul_pos hCb₀ hρ₁n
  have hinl {x : Site C.size} {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (hX : X ∈ S.ξ.treated) (hx : x ∈ (C.pi n S.t.1.label.ord_le).unionSites X) : InLayer S.Φ.D₀.toSeqDom P.Ω P.j n (x.cast S.Φ.D₀.size_eq_N0) := by
    refine ⟨hPj.ge, ?_, fun h ↦ absurd h (by rw [hPj]; exact lt_irrefl n)⟩
    rw [hΩP n]
    exact S.Φ.D₀.ef_cast_mem_toTorus_iff.2 (S.A.h𝒳.unionSites_subset_chainNewSeq_Ω S.A.hL hX hx)
  have hT := S.Φ.D₀.ef_preimage_toTorus T₀
  have hfn : S.Φ.ρ.factor q P.j n ≤ 1 := (hfac hPj.ge).2
  have hbox : S.t.1.label.IsBoxArgument (S.op n) S.ξ.treated S.A.𝔫 S.A.R B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (C₃ K.sizeFree) ε D.Y U₀ (Form1.cast S.Φ.D₀.size_eq_N0.symm F.A) S.A.centre.box := by
    refine ⟨fun X hX hXY ↦ ?_, fun X hX hXY b hb ↦ ?_, fun X hX hXY ↦ by rw [hε, hU₀]; exact hA.box X hX hXY⟩
    · refine (Scales.plaqSmallOn_fieldAverage (S := C.toScales) B.hr hn (isUnion_cells_unionSites S.t.1.label X) (hv.ρ₀_nonneg n) ((hρ₀ n).trans (hQ₁.trans (S.hCL ▸ hm₅))) fun q hq ↦ ?_).mono ?_
      · obtain ⟨x, μ, ν⟩ := q
        obtain ⟨hlt, hc⟩ := mem_plaquettesIn.1 hq
        have hp := hE.plaq_real n (x.cast S.Φ.D₀.size_eq_N0) (hinl hX (hc (mem_plaqCorners_self x μ ν))) μ ν hlt.ne (by
          rw [hXP]
          exact (plaqIn_fineSet_cast_iff hT).2 (hc.trans (hXT hX hXY)))
        rw [hUP, plaq_cast, S.Φ.D₀.a0_toSeqDom, S.Φ.D₀.sp_toSeqDom] at hp
        rw [coe_plaqDev]
        exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hv.ρ₀_nonneg n) hfn) (sq_nonneg _))
      · have h₄ : S.Φ.ρ.ρ₀ n ≤ K.Cα * S.Φ.ρ.ρ₁ n := hCα ▸ hv.ρ₀_le n
        have h₅ : 2 * K.Cα * S.Φ.ρ.ρ₁ n ≤ Cb * S.Φ.ρ.ρ₁ n := mul_le_mul_of_nonneg_right hCbα hρ₁n.le
        rw [hε]
        linarith only [h₄, h₅]
    · obtain ⟨μ, x⟩ := b
      have hp := hE.form_sup n (x.cast S.Φ.D₀.size_eq_N0) (hinl hX (mem_bondsIn.1 hb).1) μ (by
        rw [hXP]
        exact (cast_mem_bondsOf_fineSet_iff hT).2 (bondsIn_mono (hXT hX hXY) hb))
      have hp' : C.spacing n * ‖Form1.cast S.Φ.D₀.size_eq_N0.symm F.A μ x‖ ≤ S.Φ.ρ.ρ₁ n := by
        rw [S.Φ.D₀.sp_toSeqDom] at hp
        rw [Form1.cast_apply_eq]
        exact hp.trans (mul_le_of_le_one_left hρ₁n.le hfn)
      rw [hε]
      exact (mul_le_mul_of_nonneg_left hp' (by linarith only [hC₃ K.sizeFree])).trans (mul_le_mul_of_nonneg_right hCb₃ hρ₁n.le)
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have h16 : (C.M : ℝ) ^ 16 * ε ≤ c₁ K.sizeFree := by
    rw [hCM, hε, ← mul_assoc]
    exact (hle (hρ₁ n) hq₂ (by linarith only [hQ, hq₁, hq₃, hΛ₀])).trans hm₁
  have h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁ K.sizeFree := by
    rw [hCM, hε, show M ^ 5 * (C.R n : ℝ) * (Cb * S.Φ.ρ.ρ₁ n) = M ^ 5 * Cb * ((C.R n : ℝ) * S.Φ.ρ.ρ₁ n) by ring]
    exact (hle hRρ hq₃ (by linarith only [hQ, hq₁, hq₂, hΛ₀])).trans hm₁
  have hc₁₂ (b : ℝ) (hb₁ : 1 ≤ b ∧ b ≤ bm) : b * Real.exp (112 * S.A.κ) * (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ≤ S.A.E.new.c₁₂ := by
    rw [hsup.new.c₁₂_eq, S.hκ, hCM, hε]
    refine le_trans ?_ ((hle (hρ₁ n) hΛ₀ (by linarith only [hQ, hq₁, hq₂, hq₃])).trans hm₄)
    have h₄ : 6400 * K.B₈ * M ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) ≤ 6400 * |K.B₈| * M ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self K.B₈) (by norm_num)) (by positivity)) (mul_nonneg hCb₀.le hρ₁n.le)
    have h₅ : 0 ≤ 6400 * |K.B₈| * M ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (by positivity) (mul_nonneg hCb₀.le hρ₁n.le)
    calc b * Real.exp (112 * K.κ₁) * (6400 * K.B₈ * M ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) ≤ b * Real.exp (112 * K.κ₁) * (6400 * |K.B₈| * M ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) :=
          mul_le_mul_of_nonneg_left h₄ (mul_nonneg (zero_le_one.trans hb₁.1) (Real.exp_pos _).le)
      _ ≤ bm * Real.exp (112 * K.κ₁) * (6400 * |K.B₈| * M ^ 7 * (Cb * S.Φ.ρ.ρ₁ n)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb₁.2 (Real.exp_pos _).le) h₅
      _ = Λ * S.Φ.ρ.ρ₁ n := by rw [hΛ]; ring
  have hpar : CubeSystem.IsCubeParameters S.A.κ (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (shrink 1 D.Y) (pieceParameters D s).s₃ := by
    refine ⟨fun i hi _ ↦ Finset.piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
    rw [S.hκ]
    by_cases hi : i ∈ shrink 1 D.Y
    · rw [show (pieceParameters D s).s₃ i = s 2 i from Finset.piecewise_eq_of_mem _ _ _ hi]
      exact ((norm_le_pi_norm (s 2) i).trans (norm_le_pi_norm s 2)).trans_lt (mem_ball_zero_iff.1 hs)
    · rw [show (pieceParameters D s).s₃ i = 0 from Finset.piecewise_eq_of_notMem _ _ _ hi, norm_zero]
      exact Real.exp_pos _
  have hn0 : n ≠ 0 := (Nat.zero_lt_of_lt S.lt).ne'
  have hroom : (24 + 2 * S.A.E.new.RW) * C.L ^ S.A.E.eW * C.L ≤ C.L ^ C.eM := by
    rw [hsup.new.RW_eq, hsup.eW_eq, S.hCL]
    have h₇ : B.L ^ K.eMc * B.L ≤ B.L ^ C.eM := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hL₀ (((Nat.add_le_add_right S.heMc 1).trans (Nat.le_succ _)).trans C.eM₂_add_two_le)
    refine le_trans ?_ h₇
    refine Nat.mul_le_mul_right _ (le_trans ?_ ((Nat.le_mul_of_pos_right _ hL₀).trans hwb))
    rw [LocalisationWalkConstants.walkBlock]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (le_max_left _ _))
    calc 24 + 2 * (200 * B.L) ≤ (20 + 2 * (200 * B.L)) * 2 := by omega
      _ ≤ (20 + 2 * (200 * B.L)) * B.L := Nat.mul_le_mul_left _ ((by norm_num : 2 ≤ 28).trans B.hL)
  have hVU : ∀ b' ∈ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites D.Y), b' ∉ bondsIn T₀ → P.Ub.cast S.Φ.D₀.size_eq_N0.symm b'.1 b'.2 = U₀.toConfig b'.1 b'.2 := fun b' _ hb' ↦ by
    rw [Config.cast_apply_eq]
    exact hoff b' hb'
  have hfin (b : ℝ) (hb₁ : 1 ≤ b) (hb₂ : b * Real.exp (112 * S.A.κ) * (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ≤ S.A.E.new.c₁₂) := H K.sizeFree huse S.heMc hu₃ hu hY₃ hadm hm₁ hm₀.le hm₃ hC₁₉ hθ hε₀ h16 h5 hn0 hsup.new_domain hroom hT₀ hrep (fun i hi ↦ (hform i hi).trans hQ₁) (fun i hi ↦ (hsize i hi).trans hQ₁) hregU hbox hb₁ hb₂ hpar (PairData.eqOnBondsIn_onBonds S.Φ.D₀ P T₀) hVU
  have hfins (b : ℝ) (hb₁ : 1 ≤ b) (hb₂ : b * Real.exp (112 * S.A.κ) * (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ≤ S.A.E.new.c₁₂) := H K.sizeFree (E := { S.A.E with new := S.A.E.new.shrink }) huse S.heMc hu₃ hu hY₃ hadms hm₁ hm₀.le hm₃ hC₁₉ hθ hε₀ h16 h5 hn0 hsup.new_domain hroom hT₀ hrep (fun i hi ↦ (hform i hi).trans hQ₁) (fun i hi ↦ (hsize i hi).trans hQ₁) hregU hbox hb₁ hb₂ hpar (PairData.eqOnBondsIn_onBonds S.Φ.D₀ P T₀) hVU
  rw [show K.sizeFree.c₉ = K.c₉ from rfl, ← S.hsize.2, hT₀] at hfin
  rw [hT₀] at hfins
  have hgau : (S.firstFrame D.Y P F).gauge = 1 := rfl
  refine ⟨fun b hb hb' ↦ ⟨(hfins b hb (hc₁₂ b ⟨hb, hb'.trans (hbm ▸ le_max_left _ _)⟩)).1, (hfin b hb (hc₁₂ b ⟨hb, hb'.trans (hbm ▸ le_max_left _ _)⟩)).2.1⟩, fun μ x ↦ ⟨Label.AreSmallOld.firstField_mem_lieC hgau μ x, ?_⟩, fun x hx hx' ↦ ?_⟩
  · -- the field on every bond
    have hB₈ : 0 < K.B₈ := one_pos.trans_le K.hfree.one_le
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (112 * S.A.κ) * (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) := ⟨_, rfl⟩
    have hX₀ : 0 < X := by
      rw [hX, hε, hCM]
      exact mul_pos (Real.exp_pos _) (mul_pos (mul_pos (mul_pos (by norm_num) hB₈) (pow_pos hM₀ 7)) (mul_pos hCb₀ hρ₁n))
    have hX₁ : X ≤ S.A.E.new.c₁₂ := by
      have h₅ := hc₁₂ 1 ⟨le_rfl, hbm₁⟩
      rwa [one_mul, ← hX] at h₅
    have hc₀ : 0 < S.A.E.new.c₁₂ := hX₀.trans_le hX₁
    have hb₁ : 1 ≤ S.A.E.new.c₁₂ / X := (one_le_div hX₀).2 hX₁
    have hb₂ : S.A.E.new.c₁₂ / X * Real.exp (112 * S.A.κ) * (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ≤ S.A.E.new.c₁₂ := by
      rw [mul_assoc, ← hX, div_mul_cancel₀ _ hX₀.ne']
    refine (Label.AreSmallOld.spacing_mul_norm_firstField_le hgau (hfin _ hb₁ hb₂).1 hb₁ (hfin _ hb₁ hb₂).2.1 μ x).trans (le_of_eq ?_)
    rw [div_div_cancel₀ hc₀.ne', hsup.new.C₁₉_eq, hsup.new.θ_eq, show C.L = B.L from S.hCL, hX, S.hκ, hCM, hε, hM]
    change _ = K.Wc.C₁₉ * (8 * summationC1 B.L (1 / 2) (K.Wc.δ / 4 / 2)) * (Real.exp (112 * K.κ₁) * (6400 * K.B₈ * ((B.L : ℝ) ^ K.e) ^ 7 * Cb)) * S.Φ.ρ.ρ₁ n
    ring
  · -- the field near the boundary
    rw [show S.A.𝔫.toBoundaryParams.eMc = K.sizeFree.eMc from huse.eMc_eq] at hx'
    have h₅ := (hfin 1 le_rfl (hc₁₂ 1 ⟨le_rfl, hbm₁⟩)).2.2 x (siteNbhd_mono subset_rfl (Nat.succ_le_of_lt (Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)))) (siteNbhd_mono inter_subset_left le_rfl (mem_inter.1 hx).2)) hx'
    have hXn : ∀ w : Site C.size, Blocks.dinf x w ≤ C.L ^ (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x + 1 → w ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X :=
      fun w hw ↦ S.A.h𝒳.mem_firstSetting_X_of_dinf_le S.A.𝔫.toBoundaryParams hx hw
    have hUU : EqOnBondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X
        ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig U₀.toConfig := by
      rw [hU₀]; exact SupportField.eqOnBondsIn_toConfig_extend_restrict _ _ 1
    rw [hsup.new.β_eq, ← hβ, ← K.hν.2.2.2.2] at h₅
    rw [unitNorm_congr hUU (mem_inter.1 hx).1 (fun μ ↦ hXn _ ((dinf_self_add_unit x μ).trans (Nat.le_add_left _ _))), LocalisedSetting.unitHolder_congr_field hUU hXn]
    refine h₅.trans ?_
    obtain ⟨i, hi⟩ : ∃ i, i = (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x := ⟨_, rfl⟩
    have hin' : i ≤ n := hi ▸ (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
    change _ * (1 / 4 : ℝ) ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) ≤ K.cb * (2⁻¹ ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * S.Φ.ρ.ρ₀ ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x))
    rw [← hi, hsup.new.C₁₉_eq, hsup.new.θ_eq, S.hκ, hCM, hε]
    -- the radii of the layers
    have h₆ := hv.quarter_pow_mul_le hin'
    have h₇ : S.Φ.ρ.ρ₁ n ≤ K.Cρ * S.Φ.ρ.ρ₀ n := by
      rw [S.hρ]
      change a.α₁ (min n C.k) / f ≤ K.Cρ * (a.α₀ (min n C.k) / f)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hrat K.Cρ h₄' _ (min_le_right _ _)) hf₀.le
    have h₈ := hM₀' K.sizeFree Cb M (by
      have h₉ : (K.e : ℝ) ≤ M := by rw [hM]; exact_mod_cast (Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le B.hL)).le
      exact (Nat.le_ceil _).trans ((Nat.cast_le.2 ((le_max_right _ _).trans he')).trans h₉))
    obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ℝ, Ξ = C₃₆ K.sizeFree K.Wc.C₁₉ (K.Wc.δ / 4) * Real.exp (112 * K.κ₁ - K.Wc.δ / 4 / 2 * M) * M ^ 7 * Cb := ⟨_, rfl⟩
    have hΞ₀ : 0 ≤ Ξ := by
      rw [hΞ]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hC₃₆ K.sizeFree _ _ K.Wc.C₁₉_nonneg) (Real.exp_pos _).le) (pow_pos hM₀ 7).le) hCb₀.le
    have hΞ₁ : Ξ * K.Cρ ≤ K.cb := by
      refine le_trans (le_of_eq ?_) h₈
      rw [hΞ, sub_eq_add_neg, Real.exp_add]
      change _ = C₃₆ K.sizeFree K.Wc.C₁₉ (K.Wc.δ / 4) * Real.exp (112 * K.κ₁) * Cb * K.Cρ * Real.exp (-(K.Wc.δ / 4 / 2 * M)) * M ^ 7
      ring
    calc C₃₆ K.sizeFree K.Wc.C₁₉ (K.Wc.δ / 4) * Real.exp (112 * K.κ₁ - K.Wc.δ / 4 / 2 * M) * M ^ 7 * (Cb * S.Φ.ρ.ρ₁ n) * (1 / 4) ^ (n - i) = Ξ * S.Φ.ρ.ρ₁ n * (1 / 4) ^ (n - i) := by rw [hΞ]; ring
      _ ≤ Ξ * (K.Cρ * S.Φ.ρ.ρ₀ n) * (1 / 4) ^ (n - i) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₇ hΞ₀) (by positivity)
      _ = Ξ * K.Cρ * ((1 / 4) ^ (n - i) * S.Φ.ρ.ρ₀ n) := by ring
      _ ≤ K.cb * ((1 / 4) ^ (n - i) * S.Φ.ρ.ρ₀ n) := mul_le_mul_of_nonneg_right hΞ₁ (mul_nonneg (by positivity) (hv.ρ₀_nonneg n))
      _ ≤ K.cb * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) := mul_le_mul_of_nonneg_left h₆ K.hcb.le

end CoreLean.WilsonLoop

end
