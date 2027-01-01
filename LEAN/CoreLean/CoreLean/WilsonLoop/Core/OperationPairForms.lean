module

public import CoreLean.WilsonLoop.Core.ExplicitPairRep
public import CoreLean.WilsonLoop.Core.FirstLinkUnitNorm
public import CoreLean.WilsonLoop.Core.OperationArgumentFamily
public import CoreLean.WilsonLoop.Core.OperationPieceGeometry
public import CoreLean.WilsonLoop.Core.OuterOperationMargins

/-!
# The forms of a pair of an operation on the lattice of the label

Core, `def:evaluation-pairs`, `def:chain-base`(iii), `prop:first-configuration`: the form of the base and the form `A'` with `𝐔 = e^{ia₀A'}U` of a pair over the gauge field of an operation, continued by zero, with their bounds in the layers of the new sequence.

## Main statements

* `DomainSeq.cast_restrictOn_bounds`: the bounds of a form on the domain of a pair, on the lattice of the label.
* `OperationSetting.IsArgumentFamily.forms`: **the two forms of a member of the family**.
* `OperationSetting.IsArgumentFamily.isBoxArgument`: **the hypotheses on the boxes**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Transports Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField SequenceOperators LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The bounds of a form on the domain of a pair** (Core, `def:evaluation-pairs`), read on the lattice of the label: the form is continued by zero, and the layer of a site is that of the sequence `D`. -/
theorem DomainSeq.cast_restrictOn_bounds (hG : G.LieInput) {C : CubeSystem} {R₀ R : ℕ} [NeZero R₀] [NeZero R] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {X₀ : Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {j : ℕ} {t : ℕ → ℝ}
    {V : Config N C.size} {A : Form1 N (SequenceAverages.N0 D₀.toSeqDom)} {c : Form1 N C.size} (hΩ : ∀ i, Ω i = C.toScales.toTorus (D.Ω i)) (hj : ∀ x, D.toDomSeq.sc x ≤ j) (ht : ∀ i ≤ j, 0 ≤ t i)
    (hmem : ∀ μ x, x ∈ bondsOf (fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) μ → A μ x ∈ G.lieC) (hsup : ∀ i x, InLayer D₀.toSeqDom Ω j i x → ∀ μ, x ∈ bondsOf (fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) μ → sp D₀.toSeqDom.L D₀.toSeqDom.k i * ‖A μ x‖ ≤ t i)
    (hgrad : ∀ i x, InLayer D₀.toSeqDom Ω j i x → ∀ μ ν, PlaqIn (fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) μ ν x → sp D₀.toSeqDom.L D₀.toSeqDom.k i ^ 2 * ‖gradU (aC D₀.toSeqDom) (V.cast D₀.size_eq_N0) A (μ, ν) x‖ ≤ t i)
    (hc : c = Form1.cast D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) A)) :
    (∀ μ x, c μ x ∈ G.lieC ∧ C.spacing (D.toDomSeq.sc x) * ‖c μ x‖ ≤ t (D.toDomSeq.sc x)) ∧ (∀ b ∉ bondsIn X₀, c b.1 b.2 = 0) ∧ (∀ b ∈ bondsIn X₀, c b.1 b.2 = A b.1 (b.2.cast D₀.size_eq_N0)) ∧
      ∀ μ ν x, plaqCorners x μ ν ⊆ X₀ → C.spacing (D.toDomSeq.sc x) ^ 2 * ‖gradU (C.spacing 0 : ℂ) V c (μ, ν) x‖ ≤ t (D.toDomSeq.sc x) := by
  have hXt := D₀.ef_preimage_toTorus X₀
  have hbd {μ : Fin 4} {x : Site C.size} : x.cast D₀.size_eq_N0 ∈ bondsOf (fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) μ ↔ (μ, x) ∈ bondsIn X₀ := cast_mem_bondsOf_fineSet_iff hXt
  have hlay (x : Site C.size) : InLayer D₀.toSeqDom Ω j (D.toDomSeq.sc x) (x.cast D₀.size_eq_N0) := by
    refine ⟨hj x, ?_, fun _ h ↦ ?_⟩
    · rw [hΩ]
      exact D₀.ef_cast_mem_toTorus_iff.2 (D.toDomSeq.mem_sc x)
    · rw [hΩ] at h
      exact Nat.not_succ_le_self (D.toDomSeq.sc x) ((D.toDomSeq.mem_iff x (D.toDomSeq.sc x + 1)).1 (D₀.ef_cast_mem_toTorus_iff.1 h))
  have hin {μ : Fin 4} {x : Site C.size} (h : (μ, x) ∈ bondsIn X₀) : c μ x = A μ (x.cast D₀.size_eq_N0) := by
    rw [hc, Form1.cast_apply_eq]
    exact Form1.restrictOn_apply_of_mem A (hbd.2 h)
  have hoff {μ : Fin 4} {x : Site C.size} (h : (μ, x) ∉ bondsIn X₀) : c μ x = 0 := by
    rw [hc, Form1.cast_apply_eq]
    exact Form1.restrictOn_apply_of_notMem A fun h' ↦ h (hbd.1 h')
  refine ⟨fun μ x ↦ ?_, fun b hb ↦ hoff hb, fun b hb ↦ hin hb, fun μ ν x hx ↦ ?_⟩
  · by_cases h : (μ, x) ∈ bondsIn X₀
    · have h₁ := hsup _ _ (hlay x) μ (hbd.2 h)
      rw [D₀.sp_toSeqDom] at h₁
      rw [hin h]
      exact ⟨hmem μ _ (hbd.2 h), h₁⟩
    · rw [hoff h, norm_zero, mul_zero]
      exact ⟨(G.lieCSubmodule hG).zero_mem, ht _ (hj x)⟩
  · have h₁ := hgrad _ _ (hlay x) μ ν ((plaqIn_fineSet_cast_iff hXt).2 hx)
    rw [D₀.sp_toSeqDom] at h₁
    obtain ⟨c₀, c₁, c₂, c₃⟩ := plaqCorners_subset_iff.1 hx
    have e₁ : (ν, x) ∈ bondsIn X₀ := mem_bondsIn.2 ⟨c₀, c₂⟩
    have e₂ : (ν, x + unit _ μ) ∈ bondsIn X₀ := mem_bondsIn.2 ⟨c₁, c₃⟩
    have haC : aC D₀.toSeqDom = (C.spacing 0 : ℂ) := congrArg _ D₀.a0_toSeqDom
    have e₃ : gradU (C.spacing 0 : ℂ) V c (μ, ν) x = gradU (aC D₀.toSeqDom) (V.cast D₀.size_eq_N0) A (μ, ν) (x.cast D₀.size_eq_N0) := by
      have e₄ : A = Form1.cast D₀.size_eq_N0 (Form1.cast D₀.size_eq_N0.symm A) := by rw [Form1.cast_cast, Form1.cast_rfl]
      rw [haC, e₄]
      change Dfw (C.spacing 0 : ℂ) V μ (c ν) x = Dfw (C.spacing 0 : ℂ) (V.cast D₀.size_eq_N0) μ (Form1.cast D₀.size_eq_N0 (Form1.cast D₀.size_eq_N0.symm A) ν) (x.cast D₀.size_eq_N0)
      rw [Dfw_cast]
      simp only [Dfw, hin e₁, hin e₂, Form1.cast_apply_eq]
    rw [e₃]
    exact h₁

namespace OperationSetting.IsArgumentFamily

variable [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} {S : OperationSetting G K T f c ϖ a C n} {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx}
  {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → Label.ComponentFields C n (S.op n).toOperationParams G} {p : PairData S.Φ.D₀.toSeqDom N} {Pz : ℂ → PairData S.Φ.D₀.toSeqDom N} {Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom}

/-- **The two forms of a member of the family** (Core, `def:evaluation-pairs`, `def:chain-base`(iii)): the form `𝐒₀` of the base and the form `A'` of the pair, continued by zero, have values in `𝔤^c`, and in the layer `m` of the new sequence they are at most `ρ_{1,m}/a_m`, with the first differences of `𝐒₀` at most `ρ_{1,m}/a_m²` in
the domain of the pair; and the pair is `𝐔 = e^{ia₀A'}U` on every bond. -/
theorem forms (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {T₀ : Finset (Site C.size)} (hT₀ : T₀ = (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)) {form₀ A' : Form1 N C.size}
    (h₀ : form₀ = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).base)) (hA' : A' = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).A)) :
    (∀ μ x, form₀ μ x ∈ G.lieC ∧ C.spacing ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * ‖form₀ μ x‖ ≤ S.Φ.ρ.ρ₁ ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x)) ∧
      (∀ μ ν x, plaqCorners x μ ν ⊆ T₀ → C.spacing ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) ^ 2 * ‖gradU (C.spacing 0 : ℂ) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig form₀ (μ, ν) x‖ ≤ S.Φ.ρ.ρ₁ ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x)) ∧
      (∀ μ x, A' μ x ∈ G.lieC ∧ C.spacing ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * ‖A' μ x‖ ≤ S.Φ.ρ.ρ₁ ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x)) ∧
      (Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm = expMul (C.spacing 0 : ℂ) A' (S.A.centre.chainOf S.ξ.treated fc).base.toConfig := by
  obtain ⟨P, hP⟩ : ∃ P, P = Pz (y * Complex.I) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Fz (y * Complex.I) := ⟨_, rfl⟩
  obtain ⟨hPj, hPΩ, hPX, hPU⟩ := hA.fixed (y * Complex.I)
  obtain ⟨⟨ro, tw, Ro, -, hbase⟩, hE⟩ := hA.mem y hy
  have hoff := hA.off (y * Complex.I)
  rw [← hP] at hPj hPΩ hPX hPU hoff h₀ hA' ⊢
  rw [← hP, ← hF] at hE hbase
  rw [← hF] at h₀ hA'
  dsimp only at hE
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  replace hPj : P.j = n := hPj.trans hA.order
  have hXP : P.X = C.toScales.toTorus T₀ := by rw [hT₀]; exact hPX.trans hA.set
  have hΩP : ∀ i, P.Ω i = C.toScales.toTorus ((S.A.h𝒳.chainNewSeq S.A.hL).Ω i) := fun i ↦ (congrFun hPΩ i).trans (hA.domains i)
  have hUP : P.U = (S.A.centre.chainOf S.ξ.treated fc).base.toConfig.cast S.Φ.D₀.size_eq_N0 := hPU.trans hA.gauge
  have hsc (x : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x ≤ P.j := by
    rw [hPj]
    exact (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
  have hfac {i : ℕ} (hi : i ≤ P.j) : S.Φ.ρ.factor .strict P.j i * S.Φ.ρ.ρ₁ i ≤ S.Φ.ρ.ρ₁ i := mul_le_of_le_one_left (hv.ρ₁_nonneg i) (hv.factor_mem .strict hi).2
  have hform := hbase.form
  dsimp only at hform
  rw [hXP, hUP] at hform hE
  rw [hXP] at h₀ hA'
  rw [← hT₀] at hoff
  have H₀ := DomainSeq.cast_restrictOn_bounds B.hG S.Φ.D₀ (S.A.h𝒳.chainNewSeq S.A.hL) (X₀ := T₀) (Ω := P.Ω) (j := P.j) (t := S.Φ.ρ.ρ₁) (V := (S.A.centre.chainOf S.ξ.treated fc).base.toConfig) (A := F.base) (c := form₀) hΩP hsc (fun i _ ↦ hv.ρ₁_nonneg i) hform.form_mem
    (fun i x hi μ hx ↦ (hform.form_sup i x hi μ hx).trans (hfac hi.le)) (fun i x hi μ ν hx ↦ (hform.form_grad i x hi μ ν hx).trans (hfac hi.le)) h₀
  have H₁ := DomainSeq.cast_restrictOn_bounds B.hG S.Φ.D₀ (S.A.h𝒳.chainNewSeq S.A.hL) (X₀ := T₀) (Ω := P.Ω) (j := P.j) (t := S.Φ.ρ.ρ₁) (V := (S.A.centre.chainOf S.ξ.treated fc).base.toConfig) (A := F.A) (c := A') hΩP hsc (fun i _ ↦ hv.ρ₁_nonneg i) hE.form_mem
    (fun i x hi μ hx ↦ (hE.form_sup i x hi μ hx).trans (hfac hi.le)) (fun i x hi μ ν hx ↦ (hE.form_grad i x hi μ ν hx).trans (hfac hi.le)) hA'
  refine ⟨H₀.1, H₀.2.2.2, H₁.1, funext fun μ ↦ funext fun x ↦ ?_⟩
  rw [Config.cast_apply_eq, expMul]
  by_cases hx : (μ, x) ∈ bondsIn T₀
  · have h₁ := hE.rep μ (x.cast S.Φ.D₀.size_eq_N0) ((cast_mem_bondsOf_fineSet_iff (S.Φ.D₀.ef_preimage_toTorus T₀)).2 hx)
    have h₂ := H₁.2.2.1 (μ, x) hx
    dsimp only at h₂
    rw [Config.cast_apply_cast, show aC S.Φ.D₀.toSeqDom = (C.spacing 0 : ℂ) from congrArg _ S.Φ.D₀.a0_toSeqDom, ← h₂] at h₁
    exact h₁
  · have h₂ := H₁.2.1 (μ, x) hx
    dsimp only at h₂
    rw [h₂, smul_zero, expU_zero, one_mul]
    exact hoff (μ, x) hx

/-- **The hypotheses on the boxes at a member of the family** (Core, `prop:first-configuration`): for a set `Y₃` of cubes in the domain of the pair, `ε = C_bρ_{1,n}`, and every constant `C₃` with `2C₃ ≤ C_b`, if `2C_α ≤ C_b` and `ρ_{0,n}` is below the constant of the averages. In the components the form `A'` is at most `ρ_{1,n}/a_n`. -/
theorem isBoxArgument (hA : S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) {C₃ ε : ℝ} (hC₃ : 0 ≤ C₃) (hCb₃ : 2 * C₃ ≤ Cb) (hCα : 2 * K.Cα ≤ Cb) (hε : ε = Cb * S.Φ.ρ.ρ₁ n) (hreg : S.Φ.ρ.ρ₀ n ≤ regAvgSmallConst G B.r B.L) {Y₃ : Finset (C.pi n S.t.1.label.ord_le).Idx} (hY₃ : Y₃ ⊆ Yp)
    {A' : Form1 N C.size} (hA' : A' = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).X) (Fz (y * Complex.I)).A)) :
    S.t.1.label.IsBoxArgument (S.op n) S.ξ.treated S.A.𝔫 S.A.R B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ C₃ ε Y₃ (S.A.centre.chainOf S.ξ.treated fc).base A' S.A.centre.box ∧
      ∀ X ∈ S.ξ.treated, ∀ b ∈ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites X), C.spacing n * ‖A' b.1 b.2‖ ≤ S.Φ.ρ.ρ₁ n := by
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Site C.size), T₀ = (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) := ⟨_, rfl⟩
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hρ₁ := hv.ρ₁_nonneg n
  have hs {X : Finset (C.pi n S.t.1.label.ord_le).Idx} (hX : X ∈ S.ξ.treated) {x : Site C.size} (hx : x ∈ (C.pi n S.t.1.label.ord_le).unionSites X) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x = n :=
    le_antisymm ((S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])) (((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff x n).1 (S.A.h𝒳.unionSites_subset_chainNewSeq_Ω S.A.hL hX hx))
  have hA'n : ∀ X ∈ S.ξ.treated, ∀ b ∈ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites X), C.spacing n * ‖A' b.1 b.2‖ ≤ S.Φ.ρ.ρ₁ n := fun X hX b hb ↦ by
    have h₁ := ((hA.forms hy hT₀ rfl hA').2.2.1 b.1 b.2).2
    rwa [hs hX (mem_bondsIn.1 hb).1] at h₁
  refine ⟨⟨fun X hX hXY ↦ ?_, fun X hX hXY b hb ↦ ?_, fun X hX hXY ↦ by rw [hε]; exact hA.box X hX (hXY.trans hY₃)⟩, hA'n⟩
  · obtain ⟨hPj, hPΩ, hPX, hPU⟩ := hA.fixed (y * Complex.I)
    have hE := (hA.mem y hy).2
    dsimp only at hE
    rw [hPj.trans hA.order, hPX.trans (hA.set.trans (congrArg C.toScales.toTorus hT₀.symm)), hPU.trans hA.gauge] at hE
    have hXT : (C.pi n S.t.1.label.ord_le).unionSites X ⊆ T₀ := hT₀ ▸ subset_inter (CubeGrid.unionSites_mono (hXY.trans hY₃)) fun x hx ↦ mem_union_right _ (Label.mem_treatedRegion.2 ⟨X, hX, hx⟩)
    refine (Scales.plaqSmallOn_fieldAverage (S := C.toScales) B.hr hn (Label.isUnion_cells_unionSites S.t.1.label X) (hv.ρ₀_nonneg n) (hreg.trans_eq (by rw [show C.L = B.L from S.hCL])) fun q hq ↦ ?_).mono ?_
    · obtain ⟨x, μ, ν⟩ := q
      obtain ⟨hlt, hc⟩ := mem_plaquettesIn.1 hq
      have hlay : InLayer S.Φ.D₀.toSeqDom (Pz (y * Complex.I)).Ω n n (x.cast S.Φ.D₀.size_eq_N0) := by
        refine ⟨le_rfl, ?_, fun h ↦ absurd h (lt_irrefl n)⟩
        rw [(congrFun hPΩ n).trans (hA.domains n)]
        exact S.Φ.D₀.ef_cast_mem_toTorus_iff.2 (S.A.h𝒳.unionSites_subset_chainNewSeq_Ω S.A.hL hX (hc (mem_plaqCorners_self x μ ν)))
      have hp := hE.plaq_real n (x.cast S.Φ.D₀.size_eq_N0) hlay μ ν hlt.ne ((plaqIn_fineSet_cast_iff (S.Φ.D₀.ef_preimage_toTorus T₀)).2 (hc.trans hXT))
      rw [plaq_cast, S.Φ.D₀.a0_toSeqDom, S.Φ.D₀.sp_toSeqDom] at hp
      rw [coe_plaqDev]
      exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hv.ρ₀_nonneg n) (hv.factor_mem .strict le_rfl).2) (sq_nonneg _))
    · have h₄ : S.Φ.ρ.ρ₀ n ≤ K.Cα * S.Φ.ρ.ρ₁ n := (hv.ρ₀_le n).trans_eq (by rw [S.hρ]; rfl)
      have h₅ : 2 * K.Cα * S.Φ.ρ.ρ₁ n ≤ Cb * S.Φ.ρ.ρ₁ n := mul_le_mul_of_nonneg_right hCα hρ₁
      rw [hε]
      linarith only [h₄, h₅]
  · rw [hε]
    exact (mul_le_mul_of_nonneg_left (hA'n X hX b hb) (by linarith only [hC₃])).trans (mul_le_mul_of_nonneg_right hCb₃ hρ₁)

end OperationSetting.IsArgumentFamily

end CoreLean.WilsonLoop

end
