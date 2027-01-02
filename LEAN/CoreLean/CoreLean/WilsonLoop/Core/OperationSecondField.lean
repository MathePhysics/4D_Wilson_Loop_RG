module

public import CoreLean.WilsonLoop.Core.FramedFieldBounds
public import CoreLean.WilsonLoop.Core.MinimiserComplexValues
public import CoreLean.WilsonLoop.Core.OperationBaseCurrent
public import CoreLean.WilsonLoop.Core.OperationFirstField
public import CoreLean.WilsonLoop.Core.OperationFlowBase
public import CoreLean.WilsonLoop.Core.ParameterFamiliesShrink
public import CoreLean.WilsonLoop.Core.SecondBoundaryUnits
public import CoreLean.WilsonLoop.Core.SecondFrameChain
public import CoreLean.WilsonLoop.Core.SecondLinkRadius
public import CoreLean.WilsonLoop.Core.TreatedBoxLocalFrame

/-!
# The second field of the chain of an operation

Core, `prop:membership-operation` (its second field), `prop:parameter-field`(iii), (vii), `lem:first-frame-admissible`, `lem:boundary-field-second`: for a pair of an argument of an operation the field `𝐇₂` is defined at a frame of the first configuration, with its bounds, for small couplings.

* `forSmall_secondField`: the clauses on `𝐇₂` of `Label.AreSmallOld.IsDomainDefined` and `Label.AreSmallOld.AreDomainFrames`, and the bounds of `𝐇₂` which the second link uses.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain Label.AreSmallOld Lattices SeqDom PairConcrete SequenceAverages Blocks RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The numbers of the block size beat every fixed power** (Core, `eq:boundary-constants`): `A e^{-δM}M^k ≤ b` for `M` large. -/
theorem exists_forall_mul_exp_mul_pow_le (k : ℕ) (A : ℝ) {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) : ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → A * Real.exp (-(δ * M)) * M ^ k ≤ b := by
  have h₁ : Tendsto (fun M : ℝ ↦ A / δ ^ k * ((δ * M) ^ k * Real.exp (-(δ * M)))) atTop (𝓝 (A / δ ^ k * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop hδ)).const_mul (A / δ ^ k)
  rw [mul_zero] at h₁
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (h₁.eventually (eventually_le_nhds hb))
  refine ⟨M₀, fun M hM ↦ le_trans (le_of_eq ?_) (hM₀ M hM)⟩
  have hδk : δ ^ k ≠ 0 := (pow_pos hδ k).ne'
  rw [mul_pow]
  field_simp

omit [CompactSpace G.carrier] in
/-- A field which is defined at parameters `s'` is defined at all parameters which vanish where `s'` vanish: the conditions on the frame are conditions on the cubes of the field only (Core, `prop:parameter-field`). -/
theorem DomainSeq.IsCubeFieldDefined.of_fieldCubes {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {R : ℕ} [NeZero R] {e : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R} {hG : G.LieInput} {κ : ℝ} {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B₀ : Finset (C.pi n hn).Idx} {s s' : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size}
    (h : D.IsCubeFieldDefined E A₀ s' F B₀) (hs : CubeSystem.IsCubeParameters κ A₀ B₀ s) (hsub : CubeSystem.fieldCubes A₀ s ⊆ CubeSystem.fieldCubes A₀ s') : D.IsCubeFieldDefined E A₀ s F B₀ :=
  { h with
    parameters := hs
    adm := h.adm.mono fun _ hx ↦ CubeGrid.unionSites_mono hsub hx }

/-- **The second field over the pairs of an argument** (Core, `prop:membership-operation`, its second field; `prop:parameter-field`(iii), (v), `lem:first-frame-admissible`, `lem:boundary-field-second`): let the first link have its conclusions with the constant `K₁` and with a number `ς` which is at least the constants of the reference field, of the boxes and of the base, and at most `C_m M⁷ρ₀(n)`. For small couplings the pair `(c₃, J(c₃))` of the first configuration has a frame with the transformation `k₃` of the link and with values in `G^c`, which does not depend on the parameters of the field `𝐇₂`, and in this frame the field is defined at all parameters of the pieces, and the constraint field is small for every factor up to `b₀`. The field has its values in `𝔤^c`, in the gauge `k₃` it is at most a multiple of `ρ₀(n)/a₀` on every bond, and near the boundary of `Y₂` it has the profile of the layers with the constant `cb`.
The constants `C_b` and `C_m` are chosen before the block size `M`, which is large against them (Core, `eq:boundary-constants`). -/
theorem forSmall_secondField [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) :
    ∃ KΛ : ℝ, 0 ≤ KΛ ∧ ∀ (b₀ K₁ : OperationConstants G B → ℝ) (Cm : OperationConstants G B → ℝ → ℝ), (∀ K, 1 ≤ K₁ K) →
    ∃ (w₀ m₀ : ℕ) (ε₀ : ℝ) (e₀ : OperationConstants G B → ℝ → ℕ) (Ch : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → ∀ Cb : ℝ, 0 ≤ Cb → e₀ K.sizeFree Cb ≤ K.e →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
          (q : PairSize) (p : PairData S.Φ.D₀.toSeqDom N) (Fp : BaseForms N S.Φ.D₀.toSeqDom), S.IsMember q Cb 𝒟 Yp fc p Fp →
          ∀ D ∈ 𝒟,
          ∀ (Zr : MinimiserCentre G C.toScales) (A : S.t.1.label.ChainArguments N) (W₀ : Config N C.size) (form₀ 𝔄 y₃ : Form1 N C.size) (g₀ k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
            (h₀ : Finset (C.pi n S.t.1.label.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)) (Cfl Cl e t ϑ τ₀ ς : ℝ),
            form₀ = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom p.X) Fp.base) → W₀ = expMul (C.spacing 0 : ℂ) form₀ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig →
            S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box Zr (S.A.centre.chainOf S.ξ.treated fc) t →
            S.A.h𝒳.IsFirstOutput S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box Zr (S.A.centre.chainOf S.ξ.treated fc) S.t.1.label.linkSupport Cfl Cl e (K₁ K.sizeFree) ϑ τ₀ ς ⟨W₀, form₀, g₀⟩ 𝔄 A h₀ y₃ k₃ →
            (∀ X ∈ S.ξ.treated, X ⊆ D.Y₃ → ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, A.cutReference n b.1 b.2 = S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages A.config n) n b.1 b.2) →
            0 ≤ ϑ → 0 ≤ τ₀ → t ≤ ς → ϑ ≤ ς → τ₀ ≤ ς → KΛ * (B.L : ℝ) ^ K.e * (Cb * S.Φ.ρ.ρ₁ n) ≤ ς → ς ≤ Cm K.sizeFree Cb * ((B.L : ℝ) ^ K.e) ^ 7 * S.Φ.ρ.ρ₀ n →
            ∃ F : PairFrame N C.size, F.gauge = k₃ ∧
              F.pairConfig = S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A ∧
              (∀ μ x, F.pairEntry (C.spacing 0 : ℂ) μ x = current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A) μ x) ∧
              (∀ μ x, F.config μ x ∈ G.complexified) ∧ ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
              (∀ b : ℝ, 1 ≤ b → b ≤ b₀ K →
                outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le].IsCubeFieldDefined S.A.E.outer.shrink (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃) (pieceParameters D s).s₂ F (shrink 1 D.Y₃) ∧
                outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le].IsSmallCubeData S.A.E.outer (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃) (pieceParameters D s).s₂ F b
                  (S.A.h𝒳.secondFieldRows S.A.hL S.A.𝔫.toBoundaryParams S.A.E.eW_le A.cutReference A.config F.pairConfig)) ∧
              (∀ μ x, S.A.h𝒳.secondField S.A.hL S.A.𝔫.toBoundaryParams D.Y₃ (pieceParameters D s).s₂ S.A.E.outer A.cutReference A.config F μ x ∈ G.lieC) ∧
              (∀ μ x, C.spacing 0 * ‖AdF1 k₃⁻¹ (S.A.h𝒳.secondField S.A.hL S.A.𝔫.toBoundaryParams D.Y₃ (pieceParameters D s).s₂ S.A.E.outer A.cutReference A.config F) μ x‖ ≤ Ch K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ∧
              ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).plusSites, x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
                unitNorm ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig
                    (AdF1 k₃⁻¹ (S.A.h𝒳.secondField S.A.hL S.A.𝔫.toBoundaryParams D.Y₃ (pieceParameters D s).s₂ S.A.E.outer A.cutReference A.config F)) ((S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D.spacingAt x) x +
                  (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig
                    (AdF1 k₃⁻¹ (S.A.h𝒳.secondField S.A.hL S.A.𝔫.toBoundaryParams D.Y₃ (pieceParameters D s).s₂ S.A.E.outer A.cutReference A.config F)) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le B.hL
  obtain ⟨-, hbd⟩ := (exists_secondField_boundary_frame (G := G) B.hr B.hG B.L).choose_spec
  obtain ⟨-, hcx⟩ := (DomainSeq.exists_minimiserAt_mem_complexified (G := G) B.hr B.hG B.L).choose_spec
  obtain ⟨e₁, B₀, hB₀, Hb⟩ := Label.AreSmallOld.exists_isBoxFrame_treatedBox_of_subset (N := N) B.hG (L := B.L) ((by norm_num : 5 ≤ 28).trans B.hL)
  choose! cΛ hcΛ Hb using Hb
  refine ⟨B₀ (1 / 2), hB₀ _, fun b₀ K₁ Cm hK₁ ↦ ?_⟩
  have HK (K : OperationConstants G B) := hbd (K₁ := K₁ K) (hK₁ K)
  choose c₀ hc₀ K𝔟 hK𝔟 HC using HK
  choose C₃₇ hC₃₇ H using HC
  have HS (K : OperationConstants G B) : ∃ c > (0 : ℝ), ∀ t α γ₀ : ℝ, t ≤ c → α ≤ c → γ₀ ≤ c → A₀.IsSmall B.L (200 * B.L) K.Wc.w (min K.Wc.cE (1 / 256)) (K.γw / 16) t α γ₀ :=
    A₀.exists_isSmall hL₀ (200 * B.L) K.Wc.w (lt_min K.Wc.cE_pos (by norm_num)) (div_pos K.hγw (by norm_num : (0 : ℝ) < 16))
  choose c₂ hc₂ H₂ using HS
  -- the block size against the boundary field
  have HM (K : OperationConstants G B) (Cb : ℝ) := exists_forall_mul_exp_mul_pow_le 8 (C₃₇ K K.Wc.C₁₉ (K.Wc.δ / 4) K.Wc.C₁₉_nonneg * Real.exp (112 * K.κ₁) * |Cm K Cb|) (δ := K.Wc.δ / 4 / 2) (b := K.cb) (by linarith only [K.Wc.δ_pos]) K.hcb
  choose M₀ hM₀' using HM
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = secondLinkRadius B.hr B.hG B.L := ⟨_, rfl⟩
  have hr₀' : 0 < r₀ := hr₀ ▸ secondLinkRadius_pos B.hr B.hG B.L
  refine ⟨A₀.m₁ + 4, B.Kₘ.eM₁ + B.Kₘ.R₂, r₀ / ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1)), fun K Cb ↦ max (max ⌈16 / K.Wc.δ⌉₊ e₁) ⌈M₀ K Cb⌉₊,
    fun K Cb ↦ K.Wc.C₁₉ * (8 * summationC1 B.L (1 / 2) (K.Wc.δ / 4 / 2) * (16 * Real.exp (112 * K.κ₁) * ((K𝔟 K.sizeFree + 1) * (|Cm K.sizeFree Cb| * ((B.L : ℝ) ^ K.e) ^ 8 + 1)))), by positivity,
    fun K hW hm hε Cb hCb he' T f c ϖ hf hϖ h₁ h₂ h₃ ↦ ?_⟩
  have he : ⌈16 / K.Wc.δ⌉₊ ≤ K.e := ((le_max_left _ _).trans (le_max_left _ _)).trans he'
  have hef : e₁ ≤ K.e := ((le_max_right _ _).trans (le_max_left _ _)).trans he'
  have heM : ⌈M₀ K.sizeFree Cb⌉₊ ≤ K.e := (le_max_right _ _).trans he'
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hβν : K.ν.βd = 1 / 2 := K.hν.2.2.2.2.trans hβ
  obtain ⟨bm, hbm⟩ : ∃ bm : ℝ, bm = max (b₀ K) 1 := ⟨_, rfl⟩
  have hbm₁ : 1 ≤ bm := hbm ▸ le_max_right _ _
  have hbm₀ : 0 ≤ bm := zero_le_one.trans hbm₁
  -- the numbers
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₁ : 1 ≤ M := hM ▸ one_le_pow₀ (by exact_mod_cast hL₁.le)
  have hM₀ : 0 < M := one_pos.trans_le hM₁
  have hKM : (K.e : ℝ) ≤ M := by rw [hM]; exact_mod_cast (Nat.lt_pow_self hL₁).le
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ, k₁ = K₁ K.sizeFree := ⟨_, rfl⟩
  have hk₁' : 1 ≤ k₁ := hk₁ ▸ hK₁ K.sizeFree
  obtain ⟨kb, hkb⟩ : ∃ kb : ℝ, kb = K𝔟 K.sizeFree := ⟨_, rfl⟩
  have hkb₀ : 0 ≤ kb := hkb ▸ hK𝔟 K.sizeFree
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℝ, Q₁ = 512 * (B.L : ℝ) ^ 2 * Real.sqrt N + 1 := ⟨_, rfl⟩
  have hQ₁₀ : 0 < Q₁ := by rw [hQ₁]; positivity
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = min (min (c₀ K.sizeFree) (c₂ K)) (min (min (1 / 16) K.Wc.c₁₂) (min Q₁⁻¹ (cΛ K.e))) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hmd ▸ lt_min (lt_min (hc₀ K.sizeFree) (hc₂ K)) (lt_min (lt_min (by norm_num) K.Wc.c₁₂_pos) (lt_min (inv_pos.2 hQ₁₀) (hcΛ K.e hef)))
  have hm₁ : m ≤ c₀ K.sizeFree := hmd ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hm₂ : m ≤ c₂ K := hmd ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hm₃ : m ≤ 1 / 16 := hmd ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hm₄ : m ≤ K.Wc.c₁₂ := hmd ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hm₅ : m ≤ Q₁⁻¹ := hmd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm₆ : m ≤ cΛ K.e := hmd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = |Cm K.sizeFree Cb| * M ^ 8 + 1 := ⟨_, rfl⟩
  have hT₀₁ : 1 ≤ T₀ := by rw [hT₀]; exact le_add_of_nonneg_left (by positivity)
  have hT₀₀ : 0 ≤ T₀ := zero_le_one.trans hT₀₁
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = Real.exp (112 * K.κ₁) := ⟨_, rfl⟩
  have hE₀₀ : 0 < E₀ := hE₀ ▸ Real.exp_pos _
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 6 + 5 * k₁ + 5125 * N * k₁ + 16 * bm * E₀ * (kb + 1) := ⟨_, rfl⟩
  have hA₁₁ : 0 ≤ 5125 * (N : ℝ) * k₁ := by positivity
  have hA₁₂ : 0 ≤ 16 * bm * E₀ * (kb + 1) := by positivity
  have hA₁₀ : 0 ≤ A₁ := by linarith only [hA₁, hA₁₁, hA₁₂, hk₁']
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 11 + Cb + A₁ * T₀ := ⟨_, rfl⟩
  have hq₁ : 0 ≤ A₁ * T₀ := mul_nonneg hA₁₀ hT₀₀
  have hQ₀ : 0 < Q := by linarith only [hQ, hq₁, hCb]
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ (max 8 B.L)).and (forSmall_layerRadii T (by linarith only [h₁, h₂]) (by linarith only [h₂]) hτ)).mono fun a C hnum n S 𝒟 Yp fc q p Fp hA D hD Zr A W₀ form₀ 𝔄 y₃ g₀ k₃ h₀ Cfl Cl e t ϑ τ₀ ς hform hW₀ hZ hout hcut hϑ hτ₀ htς hϑς hτς hΛς hς ↦ ?_
  obtain ⟨⟨hpos, hsm, -, -, hR⟩, hmono, -⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  -- the radii
  have hρ₀ : S.Φ.ρ.ρ₀ n ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
  have hρ₁ : S.Φ.ρ.ρ₁ n ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.2
  have hρn : 0 < S.Φ.ρ.ρ₀ n := by
    rw [S.hρ]
    exact div_pos (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1 hf₀
  have hmono₀ : ∀ i ≤ n, S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ n := fun i hi ↦ by
    rw [S.hρ]
    exact div_le_div_of_nonneg_right (hmono _ _ (min_le_min_right C.k hi) (min_le_right _ _)) hf₀.le
  obtain ⟨ρn, hρd⟩ : ∃ ρn : ℝ, ρn = S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  rw [← hρd] at hρ₀ hρn hmono₀ hς
  have hα₀ : 0 ≤ Cb * S.Φ.ρ.ρ₁ n := mul_nonneg hCb (hv.ρ₁_nonneg n)
  have hα : Cb * S.Φ.ρ.ρ₁ n ≤ m := hle hρ₁ hCb (by linarith only [hQ, hq₁])
  -- the number of the first link
  have hς₀ : 0 ≤ ς := hϑ.trans hϑς
  have hMς : M * ς ≤ T₀ * ρn := by
    have e₁ : ς ≤ |Cm K.sizeFree Cb| * M ^ 7 * ρn := hς.trans (by
      rw [← hM]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos hM₀ 7).le) hρn.le)
    calc M * ς ≤ M * (|Cm K.sizeFree Cb| * M ^ 7 * ρn) := mul_le_mul_of_nonneg_left e₁ hM₀.le
      _ = |Cm K.sizeFree Cb| * M ^ 8 * ρn := by ring
      _ ≤ T₀ * ρn := mul_le_mul_of_nonneg_right (by rw [hT₀]; exact le_add_of_nonneg_right zero_le_one) hρn.le
  have hςT : ς ≤ T₀ * ρn := (le_mul_of_one_le_left hς₀ hM₁).trans hMς
  have hT₁ : 0 ≤ T₀ * ρn := mul_nonneg hT₀₀ hρn.le
  have hAT (k : ℝ) (hk : k ≤ A₁) : k * (T₀ * ρn) ≤ m := by
    refine (mul_le_mul_of_nonneg_right hk hT₁).trans ?_
    rw [← mul_assoc]
    exact hle hρ₀ hq₁ (by linarith only [hQ, hCb])
  have hk₁ς : 0 ≤ k₁ * ς := mul_nonneg (zero_le_one.trans hk₁') hς₀
  have hk₁T : k₁ * ς ≤ k₁ * (T₀ * ρn) := mul_le_mul_of_nonneg_left hςT (zero_le_one.trans hk₁')
  have n₁ : C.M * ς ≤ c₀ K.sizeFree := by
    have e₁ := hAT 1 (by linarith only [hA₁, hA₁₁, hA₁₂, hk₁'])
    rw [one_mul] at e₁
    rw [hCM]
    exact (hMς.trans e₁).trans hm₁
  have n₂ : t + τ₀ + k₁ * ς ≤ m := by
    have e₁ := hAT (2 + k₁) (by linarith only [hA₁, hA₁₁, hA₁₂, hk₁'])
    linarith only [e₁, hk₁T, htς, hτς, hςT]
  have n₃ : 5 * (k₁ * ς + τ₀) ≤ m := by
    have e₁ := hAT (5 * k₁ + 5) (by linarith only [hA₁, hA₁₁, hA₁₂, hk₁'])
    linarith only [e₁, hk₁T, hτς, hςT]
  have n₄ : 10 * ρn + τ₀ + 5125 * N * (k₁ * ς) ≤ m := by
    have e₁ : (10 + A₁ * T₀) * ρn ≤ m := hle hρ₀ (by linarith only [hq₁]) (by linarith only [hQ, hCb])
    have e₂ : (1 + 5125 * N * k₁) * (T₀ * ρn) ≤ A₁ * (T₀ * ρn) := mul_le_mul_of_nonneg_right (by linarith only [hA₁, hA₁₂, hk₁']) hT₁
    have e₃ : 5125 * (N : ℝ) * (k₁ * ς) ≤ 5125 * (N : ℝ) * (k₁ * (T₀ * ρn)) := mul_le_mul_of_nonneg_left hk₁T (by positivity)
    linarith only [e₁, e₂, e₃, hτς, hςT]
  have n₅ : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + k₁ * ς) ≤ 1 := by
    rw [show (C.L : ℝ) = B.L from congrArg Nat.cast S.hCL]
    have e₀ : 0 ≤ t + τ₀ + k₁ * ς := add_nonneg (add_nonneg hZ.nonneg hτ₀) hk₁ς
    calc 512 * (B.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + k₁ * ς) ≤ Q₁ * (t + τ₀ + k₁ * ς) := mul_le_mul_of_nonneg_right (by rw [hQ₁]; exact le_add_of_nonneg_right zero_le_one) e₀
      _ ≤ Q₁ * Q₁⁻¹ := mul_le_mul_of_nonneg_left (n₂.trans hm₅) hQ₁₀.le
      _ = 1 := mul_inv_cancel₀ hQ₁₀.ne'
  have n₆ : t ≤ m := by linarith only [n₂, hτ₀, hk₁ς]
  -- the domains
  have hpst : S.A.IsPieceStage D := (hA.stage D hD).1
  have hDY : D.Y = Yp := (hA.stage D hD).2
  obtain ⟨-, hY₂, hY₃, hY₄, hu₂, hu₃, -⟩ := (S.isPieceGeometry ((le_max_left _ _).trans (hR n hn))).outerStageDomains (D := D) hpst
  subst hDY
  have hY₂₀ : D.Y₂.Nonempty := by
    obtain ⟨d, hd⟩ := hA.nonempty
    obtain ⟨x, hx⟩ : ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)).Nonempty := CubeGrid.unionSites_nonempty.2 ⟨d, subset_pieceBase hd⟩
    have hx₁ : x ∈ S.A.Y₁ := by
      rw [S.hY₁]
      exact CubeGrid.subset_enlargeSites _ 1 _ hx
    exact CubeGrid.unionSites_nonempty.1 ⟨x, hY₂ hx₁⟩
  have hsub {Y Y' : Finset (C.pi n S.t.1.label.ord_le).Idx} (h : (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites Y) ⊆ (C.pi n S.t.1.label.ord_le).unionSites Y') : Y ⊆ Y' := fun d hd ↦ by
    have hc : (C.pi n S.t.1.label.ord_le).centre d ∈ (C.pi n S.t.1.label.ord_le).unionSites Y := CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
    have hc' := CubeGrid.mem_unionSites.1 (h (CubeGrid.subset_enlargeSites _ 1 _ hc))
    rwa [CubeGrid.cubeOf_centre] at hc'
  have hY₂₃ : D.Y₂ ⊆ D.Y₃ := hsub hY₃
  have hYY : D.Y₃ ⊆ D.Y := hsub hY₄
  have hdom : S.t.1.label.AreConfigDomains S.ξ.treated S.t.1.label.linkSupport D.Y₂ D.Y₃ := ⟨⟨hY₂₀, hu₂⟩, ⟨hY₂₀.mono hY₂₃, hu₃⟩, hY₃, rfl⟩
  -- the centre
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have heMc : S.A.𝔫.toBoundaryParams.eMc = K.eMc := huse.eMc_eq
  have hr𝔫 : S.A.𝔫.cubeTest.r = B.r := by rw [huse.cubeTest_eq]; rfl
  have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  have hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := B.Kₘ.R₂_mul_M₁_le_pow hm
  have hmin := B.hKₘ.minimiserHyp_firstSetting huse hMc S.A.h𝒳 S.A.hL D.Y₃
  have hcen := (hA.centre D hD).centre₃
  have hZr : (S.A.centre.chainOf S.ξ.treated fc).radius = B.Kd.Cd * K.nb.ε := K.hKd ▸ hcen.radius_eq
  have hZb : (S.A.centre.chainOf S.ξ.treated fc).bound = B.Kd.B₆ := K.hKd ▸ hcen.bound_eq
  have hZb₀ : 0 ≤ (S.A.centre.chainOf S.ξ.treated fc).bound := hZ.bound_eq ▸ K.hν.2.2.2.1
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hεr : (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) * K.nb.ε ≤ r₀ := by
    have e₁ : 0 < (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := by positivity
    exact (mul_le_mul_of_nonneg_left hε e₁.le).trans (mul_div_cancel₀ r₀ e₁.ne').le
  have ha₀v : K.ν.a₀v ≤ r₀ := by rw [K.hν.1, hr₀]; exact B.ha₀''
  have hν₀ : 0 ≤ K.ν.a₀v := by rw [K.hν.1]; exact B.Kₘ.a₀v_pos.le
  have hpoly : (S.A.centre.chainOf S.ξ.treated fc).HasSmallPolydisc K.ν.a₀v r₀ := by
    have e₁ : B.Kd.Cd * K.nb.ε ≤ (|B.Kd.Cd| + 1) * K.nb.ε := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hε₀.le
    have e₂ : 0 ≤ (|B.Kd.Cd| + 1) * K.nb.ε := by positivity
    have e₃ : 0 ≤ |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) := by positivity
    refine ⟨ha₀v, ?_, ?_⟩
    · rw [hZr]
      linarith only [e₁, e₂, e₃, hεr]
    · rw [hZr, hZb]
      have e₄ : B.Kd.B₆ * (B.Kd.Cd * K.nb.ε) ≤ |B.Kd.B₆| * ((|B.Kd.Cd| + 1) * K.nb.ε) :=
        (mul_le_mul_of_nonneg_left e₁ (hZb ▸ hZb₀)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) e₂)
      linarith only [e₂, e₄, hεr]
  have hr₁ : r₀ ≤ (exists_secondField_boundary_frame (G := G) B.hr B.hG B.L).choose := hr₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hr₂ : r₀ ≤ (DomainSeq.exists_minimiserAt_mem_complexified (G := G) B.hr B.hG B.L).choose := hr₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  -- the first configuration has values in `G^c`
  have hc₃ : ∀ μ x, S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) A μ x ∈ G.complexified := by
    exact hcx G.carrier_le_complexified (S := C.toScales) S.hCL hmT (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D' hmin.toMinimiserUniquenessHyp.two_mul_L_le
      (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y hmin.hasCollar K.ν.a₀v (S.A.h𝒳.firstLink S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated fc)) hν₀ (ha₀v.trans hr₂) hZb₀
      (hpoly.bound_mul_radius_le.trans hr₂) _ hout.isFirstConfig.isDefined
  -- the operators admit the argument
  have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
  have hwb : K.Wc.walkBlock * B.L ≤ B.L ^ K.eMc := K.Wc.walkBlock_mul_le hW.blockSize
  have hcm : C.L ^ S.A.𝔫.toBoundaryParams.eMc ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos S.A.𝔫.toBoundaryParams.eMc_le_eM
  have hwalk : A₀.IsWalkFor outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams] n (200 * B.L) S.A.E.eW := by
    refine ⟨S.A.E.eW_le, hn, chainOuterSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL) S.A.𝔫.toBoundaryParams.M₁_le S.A.𝔫.toBoundaryParams.eMc_add_two_le, (Nat.mul_le_mul_left 10 hcm).trans_lt hA.torus, ?_, ?_⟩
    · rw [hsup.eW_eq, heMc]
      rw [S.hCL]
      refine le_trans ?_ ((Nat.le_mul_of_pos_right _ hL₀).trans hwb)
      rw [LocalisationWalkConstants.walkBlock]
      exact Nat.mul_le_mul_right _ (le_max_left _ _)
    · rw [hsup.eW_eq]
      rw [S.hCL]
      calc 6 * B.L * (21 * B.L) * B.L ^ A₀.m₁ = 126 * (B.L ^ 2 * B.L ^ A₀.m₁) := by ring
        _ ≤ B.L ^ 2 * (B.L ^ 2 * B.L ^ A₀.m₁) := Nat.mul_le_mul_right _ ((by norm_num : 126 ≤ 28 ^ 2).trans (Nat.pow_le_pow_left B.hL 2))
        _ = B.L ^ (A₀.m₁ + 4) := by ring
        _ ≤ B.L ^ K.Wc.w := Nat.pow_le_pow_right hL₀ hW.cutoff
  have hadm : A₀.AdmitsArguments outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams] S.A.E.outer.shrink K.ν.βd t (5 * (k₁ * ς + τ₀)) (10 * ρn + τ₀ + 5125 * N * (k₁ * ς)) := by
    refine ArgumentNumbers.admitsArguments_shrink (K := A₀) hsup.outer hwalk K.hγw hβν.ge (by rw [hβν]; norm_num) hZ.nonneg
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hρn.le) hτ₀) (mul_nonneg (by positivity) hk₁ς)) ?_
    rw [show C.toScales.L = B.L from S.hCL, hsup.eW_eq]
    exact H₂ K _ _ _ (n₆.trans hm₂) (n₃.trans hm₂) (n₄.trans hm₂)
  have hroom : (24 + 2 * S.A.E.outer.RW) * C.L ^ S.A.E.eW * C.L ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc := by
    rw [hsup.outer.RW_eq, hsup.eW_eq, heMc, S.hCL]
    refine le_trans (Nat.mul_le_mul_right _ ?_) hwb
    rw [LocalisationWalkConstants.walkBlock]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (le_max_left _ _))
    calc 24 + 2 * (200 * B.L) ≤ (20 + 2 * (200 * B.L)) * 2 := by omega
      _ ≤ (20 + 2 * (200 * B.L)) * B.L := Nat.mul_le_mul_left _ ((by norm_num : 2 ≤ 28).trans B.hL)
  have hcentre : S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃ ⊆ shrink 1 D.Y₃ := S.A.h𝒳.chainFieldCentre_subset.trans (Label.labelFieldCentre_subset_shrink hu₃)
  have hpar : CubeSystem.IsCubeParameters S.A.κ (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃) (shrink 1 D.Y₃) ((shrink 1 D.Y₃).piecewise 1 0) := by
    refine ⟨fun i hi _ ↦ Finset.piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
    rw [S.hκ]
    by_cases hi : i ∈ shrink 1 D.Y₃
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi, Pi.one_apply, norm_one]
      exact Real.one_lt_exp_iff.2 (one_pos.trans_le K.hκ₁)
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Pi.zero_apply, norm_zero]
      exact Real.exp_pos _
  -- the frame
  obtain ⟨F₀, hF₀, hs₀⟩ := hA.exists_baseCurrentForms (hρd ▸ hmono₀) (D := D) hY₄ hform hW₀ hτ₀ hout.isFlowBase.isBaseRep
  rw [← hρd] at hs₀
  rw [← hk₁] at hout
  obtain ⟨F, hFk, hFc, hFe, hFm, hFB, hdefs₁⟩ := hout.exists_secondFieldFrame (K := A₀) (E := S.A.E.outer.shrink) (by rw [S.hCL]; exact hA₀) hZ.isReferenceField.mem_regularFields (by rw [hβν]; norm_num) hk₁ς n₅
    (by linarith only [n₃, hm₃, hk₁ς, hτ₀]) hc₃ hF₀ hs₀ hadm hsup.outer_domain hroom hcentre hpar
  have hkc (x : Site C.size) : F.gauge x ∈ G.lieCStabilizer := by
    rw [hFk]
    exact G.complexified_le_lieCStabilizer B.hG ((sup_le G.carrier_le_complexified le_rfl) (hout.isFirstConfig.gauge_mem x))
  refine ⟨F, hFk, hFc, hFe, hFm, fun s hs ↦ ?_⟩
  -- the parameters of a piece
  have hpar' : CubeSystem.IsCubeParameters S.A.κ (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃) (shrink 1 D.Y₃) (pieceParameters D s).s₂ := by
    refine ⟨fun i hi _ ↦ Finset.piecewise_eq_of_notMem _ _ _ hi, fun i _ ↦ ?_⟩
    rw [S.hκ]
    by_cases hi : i ∈ shrink 1 D.Y₃
    · rw [show (pieceParameters D s).s₂ i = s 1 i from Finset.piecewise_eq_of_mem _ _ _ hi]
      exact ((norm_le_pi_norm (s 1) i).trans (norm_le_pi_norm s 1)).trans_lt (mem_ball_zero_iff.1 hs)
    · rw [show (pieceParameters D s).s₂ i = 0 from Finset.piecewise_eq_of_notMem _ _ _ hi, norm_zero]
      exact Real.exp_pos _
  have hdefs := hdefs₁.of_fieldCubes hpar' fun i hi ↦ by
    rcases mem_union.1 hi with hi | hi
    · exact mem_union_left _ hi
    · obtain ⟨hi₀, hi₁⟩ := CubeSystem.mem_parameterCubes.1 hi
      refine mem_union_right _ (CubeSystem.mem_parameterCubes.2 ⟨hi₀, ?_⟩)
      have hi₂ : i ∈ shrink 1 D.Y₃ := by
        by_contra h
        exact hi₁ (Finset.piecewise_eq_of_notMem _ _ _ h)
      rw [Finset.piecewise_eq_of_mem _ _ _ hi₂]
      exact one_ne_zero
  have hdef := hdefs.of_shrink
  -- the boxes
  have hfa : ∀ (r' : ℝ) (hr' : G.IsLogRadius r'), r' = B.r → fieldAverage C.toScales B.hr n hn (S.A.centre.chainOf S.ξ.treated fc).base = fieldAverage C.toScales hr' n hn (S.A.centre.chainOf S.ξ.treated fc).base := by
    rintro _ _ rfl; rfl
  have houter : ∀ X ∈ S.ξ.treated, X ⊆ D.Y₃ → (S.A.centre.box X).outer = fieldAverage C.toScales S.A.𝔫.cubeTest.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base := fun X hX hXY ↦ by
    rw [hA.box X hX (hXY.trans hYY)]
    exact hfa _ _ hr𝔫
  have hframe : ∀ X ∈ S.ξ.treated, X ⊆ D.Y₃ → ∃ v A', IsBoxFrame C.toScales G n (1 / 2) (B₀ (1 / 2) * (B.L : ℝ) ^ K.e * (Cb * S.Φ.ρ.ρ₁ n)) (S.t.1.label.treatedBox (S.op n).toOperationParams X) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig v A' := fun X hX hXY ↦ by
    obtain ⟨v, A', h⟩ := Hb K.e hef (C := C) S.hCL S.hCe (n := n) (S.hCL.le.trans ((le_max_right _ _).trans (hR n hn))) (ℓ := S.t.1.label) (P := (S.op n).toOperationParams) (𝒳 := S.ξ.treated) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (α := Cb * S.Φ.ρ.ρ₁ n) hα₀ (hα.trans hm₆) hA.regular (X := X) hX
      (subset_inter (CubeGrid.unionSites_mono (hXY.trans hYY)) fun x hx ↦ mem_union_right _ (Label.mem_treatedRegion.2 ⟨X, hX, hx⟩))
    exact ⟨v, A', h _ (by norm_num) (by norm_num)⟩
  have htΛ : 0 ≤ B₀ (1 / 2) * (B.L : ℝ) ^ K.e * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (mul_nonneg (hB₀ _) (by positivity)) hα₀
  have hθ : 2 ≤ K.Wc.δ / 4 / 2 * C.M := by
    rw [hCM]
    have h₄ : 16 / K.Wc.δ ≤ M := (Nat.le_ceil _).trans ((Nat.cast_le.2 he).trans hKM)
    have h₆ : 16 ≤ M * K.Wc.δ := (div_le_iff₀ K.Wc.δ_pos).1 h₄
    linarith only [h₆]
  have hβE : S.A.E.outer.β = 1 / 2 := hsup.outer.β_eq
  rw [hk₁] at hout
  have hfin := H K.sizeFree K.Wc.C₁₉ (K.Wc.δ / 4) K.Wc.C₁₉_nonneg S.hCL hmT (n := n) (ℓ := S.t.1.label) (P := S.op n) (𝒳 := S.ξ.treated) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (𝔫 := S.A.𝔫) hr𝔫 hdom hmin.hasCollar hν₀ hZb₀ (hpoly.mono hr₁) hZ hout houter hframe hcut
    hϑ hτ₀ htΛ htς hϑς hτς hΛς n₁ S.A.E.outer hsup.outer.C₁₉_eq hsup.outer.θ_eq (by rw [hβE]; norm_num) hθ F (pieceParameters D s).s₂ hFk hFB hdef
  -- the constraint field is small
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 16 * E₀ * ((kb + 1) * (T₀ * ρn)) := ⟨_, rfl⟩
  have hX₀ : 0 < X := by rw [hX]; exact mul_pos (mul_pos (by norm_num) hE₀₀) (mul_pos (by linarith only [hkb₀]) (mul_pos (one_pos.trans_le hT₀₁) hρn))
  have hroom' (b : ℝ) (hb : 0 ≤ b) : 16 * b * Real.exp (112 * S.A.κ) * (K𝔟 K.sizeFree * (C.M * ς)) ≤ b * X := by
    rw [S.hκ, ← hE₀, ← hkb, hCM, hX]
    have e₁ : kb * (M * ς) ≤ (kb + 1) * (T₀ * ρn) := mul_le_mul (le_add_of_nonneg_right zero_le_one) hMς (mul_nonneg hM₀.le hς₀) (by linarith only [hkb₀])
    calc 16 * b * E₀ * (kb * (M * ς)) ≤ 16 * b * E₀ * ((kb + 1) * (T₀ * ρn)) := mul_le_mul_of_nonneg_left e₁ (by positivity)
      _ = b * (16 * E₀ * ((kb + 1) * (T₀ * ρn))) := by ring
  have hc₁₂ : S.A.E.outer.c₁₂ = K.Wc.c₁₂ := hsup.outer.c₁₂_eq
  have hbX (b : ℝ) (hb : b ≤ bm) : b * X ≤ S.A.E.outer.c₁₂ := by
    rw [hc₁₂]
    refine (mul_le_mul_of_nonneg_right hb hX₀.le).trans (le_trans (le_of_eq ?_) ((hAT (16 * bm * E₀ * (kb + 1)) (by linarith only [hA₁, hA₁₁, hk₁'])).trans hm₄))
    rw [hX]
    ring
  have hdata (b : ℝ) (hb₁ : 1 ≤ b) (hb : b * X ≤ S.A.E.outer.c₁₂) := hfin b hb₁ ((hroom' b (zero_le_one.trans hb₁)).trans hb)
  refine ⟨fun b hb hb' ↦ ⟨hdefs, (hdata b hb (hbX b (hb'.trans (hbm ▸ le_max_left _ _)))).1⟩, fun μ x ↦ DomainSeq.paramCubeField_mem_lieC (hkc x) μ, fun μ x ↦ ?_, fun x hx hx' ↦ ?_⟩
  · -- the field on every bond
    have hc₀' : 0 < S.A.E.outer.c₁₂ := hc₁₂ ▸ K.Wc.c₁₂_pos
    have hX₁ : X ≤ S.A.E.outer.c₁₂ := by
      have h₅ := hbX 1 hbm₁
      rwa [one_mul] at h₅
    have hb₁ : 1 ≤ S.A.E.outer.c₁₂ / X := (one_le_div hX₀).2 hX₁
    have h₅ := DomainSeq.spacing_mul_norm_AdF1_paramCubeField_le hdef hb₁ (hdata _ hb₁ (div_mul_cancel₀ _ hX₀.ne').le).1 μ x
    rw [hFk, div_div_cancel₀ hc₀'.ne', hsup.outer.C₁₉_eq, hsup.outer.θ_eq] at h₅
    refine h₅.trans (le_of_eq ?_)
    rw [show C.L = B.L from S.hCL, hX, hE₀, hkb, hT₀, hM, hρd]
    change _ = K.Wc.C₁₉ * (8 * summationC1 B.L (1 / 2) (K.Wc.δ / 4 / 2) * (16 * Real.exp (112 * K.κ₁) * ((K𝔟 K.sizeFree + 1) * (|Cm K.sizeFree Cb| * ((B.L : ℝ) ^ K.e) ^ 8 + 1)))) * S.Φ.ρ.ρ₀ n
    ring
  · -- the field near the boundary
    obtain ⟨𝔗, h𝔗, h𝔗X⟩ : ∃ 𝔗 : LocalisedSetting (S.A.E.eW_le.trans (by have := S.A.𝔫.toBoundaryParams.eMc_add_two_le; have := C.eM_le_mT; omega)) (27 * C.L ^ (S.A.𝔫.toBoundaryParams.eMc - S.A.E.eW)) (S.A.E.eW_le.trans (by have := S.A.𝔫.toBoundaryParams.eMc_add_two_le; have := C.eM_le_mT; omega)) (27 * C.L ^ (S.A.𝔫.toBoundaryParams.eMc - S.A.E.eW)),
        𝔗.D = outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le] ∧ 𝔗.X = (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X :=
      ⟨⟨outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le], outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le], ∅, _, fun _ ↦ subset_rfl, fun x hx ↦ absurd hx (notMem_empty x)⟩, rfl, rfl⟩
    have h₅ := ((hdata 1 le_rfl (hbX 1 hbm₁)).2 _ _ _ 𝔗 h𝔗).1
    rw [hβE, ← hβν] at h₅
    have h₆ := S.A.h𝒳.unit_secondSetting_le S.A.𝔫.toBoundaryParams hu₂ h𝔗 h𝔗X h₅ hx hx'
    refine h₆.trans ?_
    obtain ⟨i, hi⟩ : ∃ i, i = (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x := ⟨_, rfl⟩
    have hin' : i ≤ n := hi ▸ (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
    change _ ≤ K.cb * (2⁻¹ ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * S.Φ.ρ.ρ₀ ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x))
    rw [← hi, S.hκ, hCM]
    have h₇ := hv.quarter_pow_mul_le hin'
    have h₈ := hM₀' K.sizeFree Cb M ((Nat.le_ceil _).trans ((Nat.cast_le.2 heM).trans hKM))
    obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ℝ, Ξ = C₃₇ K.sizeFree K.Wc.C₁₉ (K.Wc.δ / 4) K.Wc.C₁₉_nonneg * Real.exp (112 * K.κ₁ - K.Wc.δ / 4 / 2 * M) := ⟨_, rfl⟩
    have hΞ₀ : 0 ≤ Ξ := by
      rw [hΞ]
      exact mul_nonneg (hC₃₇ K.sizeFree _ _ _) (Real.exp_pos _).le
    have hΞ₁ : Ξ * (|Cm K.sizeFree Cb| * M ^ 8) ≤ K.cb := by
      refine le_trans (le_of_eq ?_) h₈
      rw [hΞ, sub_eq_add_neg, Real.exp_add]
      change _ = C₃₇ K.sizeFree K.Wc.C₁₉ (K.Wc.δ / 4) K.Wc.C₁₉_nonneg * Real.exp (112 * K.κ₁) * |Cm K.sizeFree Cb| * Real.exp (-(K.Wc.δ / 4 / 2 * M)) * M ^ 8
      ring
    have h₉ : M * ς ≤ |Cm K.sizeFree Cb| * M ^ 8 * ρn := by
      have e₁ : ς ≤ |Cm K.sizeFree Cb| * M ^ 7 * ρn := hς.trans (by
        rw [← hM]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos hM₀ 7).le) hρn.le)
      exact (mul_le_mul_of_nonneg_left e₁ hM₀.le).trans (le_of_eq (by ring))
    rw [← hΞ]
    calc Ξ * M * ς * (1 / 4) ^ (n - i) = Ξ * (M * ς) * (1 / 4) ^ (n - i) := by ring
      _ ≤ Ξ * (|Cm K.sizeFree Cb| * M ^ 8 * ρn) * (1 / 4) ^ (n - i) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₉ hΞ₀) (by positivity)
      _ = Ξ * (|Cm K.sizeFree Cb| * M ^ 8) * ((1 / 4) ^ (n - i) * ρn) := by ring
      _ ≤ K.cb * ((1 / 4) ^ (n - i) * ρn) := mul_le_mul_of_nonneg_right hΞ₁ (mul_nonneg (by positivity) hρn.le)
      _ ≤ K.cb * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) := mul_le_mul_of_nonneg_left (by rw [hρd]; exact h₇) K.hcb.le

end CoreLean.WilsonLoop

end
