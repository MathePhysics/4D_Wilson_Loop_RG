module

public import CoreLean.WilsonLoop.Core.FirstLinkBase
public import CoreLean.WilsonLoop.Core.OperationArgumentFamily
public import CoreLean.WilsonLoop.Core.OperationPieceGeometry
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.SmallSystems

/-!
# The bases of the first link of an operation

Core, `prop:membership-operation`, `def:chain-base`(i), (iii), `lem:root-base`: over a family of pairs from the real pairs to an argument of an operation, the first link has a centre at the averages of the gauge field, and the base of every pair of the family is a base of its flow, with a constant which is small for small couplings.

## Main statements

* `forSmall_firstLinkBase`: **the centre and the bases of the first link of an operation**.

## References

* Core `prop:membership-operation`, `prop:membership-through`, `def:chain-base`, `lem:root-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages PairConcrete Cubes Label Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The centre and the bases of the first link of an operation** (Core, `prop:membership-operation`, `def:chain-base`(i), (iii), `lem:root-base`): let the block size `M_c` and the size `ϱ` of the sequences of the bases be large, and let `ε` and `η/ε` be small. Then for small couplings the averages of the gauge field of an argument have a centre
for the first link at every stage, with the constant `C_R C_b ρ_{1,n}` of the reference field, and the configuration of the base of every pair of the family is a base of the flow with a constant `τ₀`, which is below any number chosen before the thresholds. -/
theorem forSmall_firstLinkBase [ConnectedSpace G.carrier] (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) :
    ∃ (m₀ : ℕ) (ε₀ ϱ₀ : ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ → ∀ Cb : ℝ, 0 ≤ Cb →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
          (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz →
          B.CR * (Cb * S.Φ.ρ.ρ₁ n) ≤ ϑ K ∧ ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ τ₀ ≤ ϑ K ∧ ∀ D ∈ 𝒟, ∃ Zr : MinimiserCentre G C.toScales,
            S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box Zr (S.A.centre.chainOf S.ξ.treated fc) (B.CR * (Cb * S.Φ.ρ.ρ₁ n)) ∧
            ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
              (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase B.hG K.ν
                (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) Zr τ₀
                ⟨expMul (C.spacing 0 : ℂ) (Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig,
                  Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base), g₀⟩ := by
  have hL : 28 ≤ B.L := B.hL
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le hL
  have hav : B.Kₘ.a₀v ≤ baseRadius B.hr B.hG B.L := B.ha₀''.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨c₁, A, ϱ₀, hc₁, hA, H⟩ := B.moved.exists_firstLinkBase B.hKₘ hL hav
  have hA₀ : 0 < A := one_pos.trans_le hA
  refine ⟨B.Kₘ.eM₁ + B.Kₘ.R₂ + 1, min c₁ A⁻¹, ϱ₀, lt_min hc₁ (inv_pos.2 hA₀), fun K hm hε hη hϱ Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃ ↦ ?_⟩
  -- the block size
  have hpow : B.L * (B.Kₘ.R₂ + 1) * B.Kₘ.M₁ ≤ B.L ^ K.eMc := by
    have e₁ : B.Kₘ.R₂ + 1 ≤ B.L ^ B.Kₘ.R₂ := Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le hL)
    calc B.L * (B.Kₘ.R₂ + 1) * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right hL₀ hm
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans hpow
  obtain ⟨cR, hR⟩ := B.href K.eMc hpow
  have hCR : 0 ≤ B.CR := hR.nonneg
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hηε : A * K.nb.η ≤ K.nb.ε := by
    have e₁ : K.nb.η ≤ A⁻¹ * K.nb.ε := hη.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hε₀.le)
    calc A * K.nb.η ≤ A * (A⁻¹ * K.nb.ε) := mul_le_mul_of_nonneg_left e₁ hA₀.le
      _ = K.nb.ε := mul_inv_cancel_left₀ hA₀.ne' _
  -- the numbers
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (min c₁ cR) (min (min (regAvgSmallConst G B.r B.L) K.nb.ε) (min K.ν.radius (ϑ K))) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hmdef ▸ lt_min (lt_min hc₁ hR.pos) (lt_min (lt_min (regAvgSmallConst_pos G B.hr.pos hL₀) hε₀) (lt_min K.hνZ.1 (hϑ K)))
  have hmc : m ≤ c₁ := hmdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hmR : m ≤ cR := hmdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hma : m ≤ regAvgSmallConst G B.r B.L := hmdef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmε : m ≤ K.nb.ε := hmdef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmν : m ≤ K.ν.radius := hmdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmϑ : m ≤ ϑ K := hmdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLr : (1 : ℝ) ≤ (B.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL₀)
  have q₁ : 0 ≤ 2 * (B.L : ℝ) ^ 2 * Cb := by positivity
  have q₂ : 0 ≤ A * (B.CR * Cb + 1) := by positivity
  have q₃ : 0 ≤ 2 * (B.L : ℝ) ^ 2 * ϖ := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + 2 * (B.L : ℝ) ^ 2 * Cb + A * (B.CR * Cb + 1) + 2 * (B.L : ℝ) ^ 2 * ϖ := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by linarith only [hQ, q₁, q₂, q₃]
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).mono fun a C hnum n S 𝒟 Yp fc p Pz Fz hArg ↦ ?_
  obtain ⟨hpos, hsm, -, -, hRw⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hρ₀ (i : ℕ) : S.Φ.ρ.ρ₀ i ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min i C.k) (min_le_right _ _)).2.2.2.1
  have hρ₁ (i : ℕ) : S.Φ.ρ.ρ₁ i ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.2.le hf).trans (hsm (min i C.k) (min_le_right _ _)).2.2.2.2
  have hρn : 0 ≤ S.Φ.ρ.ρ₁ n := hv.ρ₁_nonneg n
  -- the gauge field
  have hα₀ : 0 ≤ Cb * S.Φ.ρ.ρ₁ n := mul_nonneg hCb hρn
  have hα₂ : 2 * ((B.L : ℝ) ^ 2 * (Cb * S.Φ.ρ.ρ₁ n)) ≤ m := by
    have e₁ : 2 * (B.L : ℝ) ^ 2 * Cb * S.Φ.ρ.ρ₁ n ≤ m := hle (hρ₁ n) q₁ (by linarith only [hQ, q₂, q₃])
    linarith only [e₁]
  have hα₁ : (B.L : ℝ) ^ 2 * (Cb * S.Φ.ρ.ρ₁ n) ≤ m := by
    have e₁ : 0 ≤ (B.L : ℝ) ^ 2 * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg (sq_nonneg _) hα₀
    linarith only [e₁, hα₂]
  have hα : Cb * S.Φ.ρ.ρ₁ n ≤ m := (le_mul_of_one_le_left hα₀ hLr).trans hα₁
  have hτ₀ : A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + m / Q) ≤ m := by
    have e₁ : B.CR * (Cb * S.Φ.ρ.ρ₁ n) ≤ B.CR * (Cb * (m / Q)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hρ₁ n) hCb) hCR
    calc A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + m / Q) ≤ A * (B.CR * (Cb * (m / Q)) + m / Q) := mul_le_mul_of_nonneg_left (add_le_add_left e₁ _) hA₀.le
      _ = A * (B.CR * Cb + 1) * (m / Q) := by ring
      _ ≤ m := hle le_rfl q₂ (by linarith only [hQ, q₁, q₃])
  have ht₀ : 0 ≤ B.CR * (Cb * S.Φ.ρ.ρ₁ n) := mul_nonneg hCR hα₀
  have ht : B.CR * (Cb * S.Φ.ρ.ρ₁ n) ≤ m := by
    have e₁ : B.CR * (Cb * S.Φ.ρ.ρ₁ n) + m / Q ≤ A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + m / Q) := le_mul_of_one_le_left (add_nonneg ht₀ hτ.le) hA
    linarith only [e₁, hτ₀, hτ]
  have hQm : m / Q ≤ m := div_le_self hm₀.le (by linarith only [hQ, q₁, q₂, q₃])
  refine ⟨ht.trans hmϑ, A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + m / Q), mul_nonneg hA₀.le (add_nonneg ht₀ hτ.le), hτ₀.trans hmϑ, fun D hD ↦ ?_⟩
  -- the critical fields
  have hϖ₂ : 2 * ((B.L : ℝ) ^ 2 * (ϖ * (m / Q))) ≤ m := by
    have e₁ : 2 * (B.L : ℝ) ^ 2 * ϖ * (m / Q) ≤ m := hle le_rfl q₃ (by linarith only [hQ, q₁, q₂])
    linarith only [e₁]
  have hϖ₀ : 0 ≤ ϖ * (m / Q) := mul_nonneg hϖ.le hτ.le
  have hϖ₁ : ϖ * (m / Q) ≤ m := by
    have e₁ : ϖ * (m / Q) ≤ (B.L : ℝ) ^ 2 * (ϖ * (m / Q)) := le_mul_of_one_le_left hϖ₀ hLr
    linarith only [e₁, hϖ₂, hϖ₀]
  have hαr (l : ℕ) (hl : l ≤ n) : S.Φ.αr l ≤ ϖ * (m / Q) := by
    have e₁ : S.Φ.ρ.reg l = ϖ * S.Φ.ρ.ρ₀ l := by rw [S.hρ]; rfl
    exact (S.hαr l (hl.trans hn)).trans (e₁.trans_le (mul_le_mul_of_nonneg_left (hρ₀ l) hϖ.le))
  -- the domains
  have hpst : S.A.IsPieceStage D := (hArg.stage D hD).1
  have hDY : D.Y = Yp := (hArg.stage D hD).2
  obtain ⟨hY₁, hY₂, hY₃, hY₄, -, -, -⟩ := (S.isPieceGeometry (hRw n hn)).outerStageDomains (D := D) hpst
  subst hDY
  have hY₃₀ : D.Y₃.Nonempty := by
    obtain ⟨d, hd⟩ := hArg.nonempty
    obtain ⟨x, hx⟩ : ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)).Nonempty := CubeGrid.unionSites_nonempty.2 ⟨d, subset_pieceBase hd⟩
    have hx₁ : x ∈ S.A.Y₁ := by
      rw [S.hY₁]
      exact CubeGrid.subset_enlargeSites _ 1 _ hx
    exact CubeGrid.unionSites_nonempty.1 ⟨x, hY₃ (CubeGrid.subset_enlargeSites _ 1 _ (hY₂ hx₁))⟩
  have hYY : D.Y₃ ⊆ D.Y := fun d hd ↦ by
    have hc : (C.pi n S.t.1.label.ord_le).centre d ∈ (C.pi n S.t.1.label.ord_le).unionSites D.Y₃ := CubeGrid.mem_unionSites.2 (by rwa [CubeGrid.cubeOf_centre])
    have hc' := CubeGrid.mem_unionSites.1 (hY₄ (CubeGrid.subset_enlargeSites _ 1 _ hc))
    rwa [CubeGrid.cubeOf_centre] at hc'
  -- the centre
  have hu : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have hcen := hArg.centre D hD
  obtain ⟨Zr, hZr, hbase⟩ := H (nb := K.nb) K.hKd hε₀.le (hε.trans (min_le_left _ _)) K.hη.le hηε hϱ (K.hKd ▸ K.hε.2) (eMc := K.eMc) K.hϱ hMc (cR := cR) (CR := B.CR) hR (ν := K.ν) K.hν.1 K.hν.2.1 (by rw [K.hν.2.2.2.2]; linarith only [B.hβd.1])
    (K.hKd ▸ K.hνZ.2.1) (K.hKd ▸ K.hνZ.2.2) (C := C) (n := n) (ℓ := S.t.1.label) (P := S.op n) (𝒳 := S.ξ.treated) S.A.h𝒳 S.A.hL (𝔫 := S.A.𝔫) hu (S.one_le.trans S.lt.le) (Y := D.Y₃) (Yp := D.Y) hY₃₀ hY₄ (R := S.A.R) (s := S.A.size) (z := S.A.centre.box)
    (Z := S.A.centre.chainOf S.ξ.treated fc) (α := Cb * S.Φ.ρ.ρ₁ n) hα₀ (hα.trans hmR) (hα₁.trans hma) (hα₂.trans hmε) (ht.trans hmc) hArg.regular (hArg.axial D hD) hcen.regular₃ (K.hKd ▸ hcen.centre₃) fun X hX hXY b hb ↦ hArg.boxField X hX (hXY.trans hYY) b hb
  refine ⟨Zr, hZr, fun y hy ↦ ?_⟩
  obtain ⟨hPj, hPΩ, hPX, hPU⟩ := hArg.fixed (y * Complex.I)
  have hroots : S.Φ.roots = stepRoots B.hG S.Φ.D₀.toSeqDom S.Φ.αr (rootBases B.Kₘ B.hr B.hG K.nb S.Φ.ρ.Kreg S.Φ.ρ.reg S.Φ.D₀) := by
    rw [StepFrame.roots, S.hmin.isSame.rootBases_eq S.Φ.c.hr B.hr S.Φ.c.hG, S.hnb]
  have hmem := hArg.mem y hy
  rw [hroots] at hmem
  exact hbase S.Φ.D₀ (αr := S.Φ.αr) (Kreg := S.Φ.ρ.Kreg) (reg := S.Φ.ρ.reg) (Q := S.Φ.Q₀) (ρ := S.Φ.ρ) (σ := .strict) (p := (Pz (y * Complex.I), Fz (y * Complex.I))) S.hβd.symm hmem (hPj.trans hArg.order) (fun i ↦ (congrFun hPΩ i).trans (hArg.domains i)) (hPX.trans hArg.set)
    (hPU.trans hArg.gauge) (a := ϖ * (m / Q)) (tb := m / Q) hϖ₀ (hϖ₁.trans hmc) (hϖ₂.trans hmε) hαr hτ.le (hQm.trans hmc) (fun i hi ↦ (mul_le_of_le_one_left (hv.ρ₁_nonneg i) (hv.factor_mem .strict hi).2).trans (hρ₁ i)) (hτ₀.trans hmε) (hτ₀.trans hmν)

end CoreLean.WilsonLoop

end
