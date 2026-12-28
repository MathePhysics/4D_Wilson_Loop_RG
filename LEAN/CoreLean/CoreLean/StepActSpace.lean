/-
`thm:fluctuation-integral` of BALABAN_CORE.tex, (ii) and (iii) on the space: the activity `𝖧(Z; q)` of a pair.

* `FluctStep.Wp`: the potential of `Y` at a pair on `Z`, zero if not `Y^∼ ⊆ Z`;
* `FluctStep.RepFam`: a holomorphic family of representatives with one real part (for `m = 0` a representative);
* `RepFam.data`, `RepFam.val`: the data of the family, and the activity of `Z` at it; `RepFam.val_le`: it is holomorphic,
  and the bound of (iii);
* `RepFam.val_gauge`: the values of two families at pairs `q`, `q^u` with `u` in `G` agree;
* `FluctStep.Hp`: the activity `𝖧(Z; q)` as a function of the pair; `Hp_eq`, `Hp_gauge`, `Hp_bg`, `Hp_le`, `Hp_holo`.
-/
module

public import CoreLean.LARepFamily
public import CoreLean.LAStepRep
public import CoreLean.StepActGauge
public import CoreLean.StepActRep

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational

variable {N : ℕ} [NeZero N]

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

/-- The potential zero. -/
def zeroPot (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) : Potential 𝒢 := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

omit [NeZero N] in
/-- The restrictions of the forms to `Z` depend analytically on the forms. -/
lemma restrK_analyticAt {S : SeqDom} (Z : Set (Tor (ellT S.L S.mT))) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : E → Form2 N (SequenceAverages.N0 S)} {t : E} (hK : AnalyticAt ℂ K t) :
    AnalyticAt ℂ (fun s => restrK S Z (K s)) t := by
  refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun x => ?_
  unfold restrK
  split_ifs
  · exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hK μ) ν) x
  · exact analyticAt_const

omit [NeZero N] in
lemma restrψ_analyticAt {S : SeqDom} (Z : Set (Tor (ellT S.L S.mT))) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ψ : E → Form0 N (SequenceAverages.N0 S)} {t : E} (hψ : AnalyticAt ℂ ψ t) :
    AnalyticAt ℂ (fun s => restrψ S Z (ψ s)) t := by
  refine analyticAt_pi_iff.2 fun x => ?_
  unfold restrψ
  split_ifs
  · exact analyticAt_pi_iff.1 hψ x
  · exact analyticAt_const

namespace FluctStep

variable {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- A polymer `Z ⊆ Λ` is a set of (ii) of `prop:localised-action`. -/
lemma zcond {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z) :
    𝒢.ZCond (X.gs Z) := by
  have h : X.gs Z ⊆ 𝒢.Λ := ((gset_subset_iff 𝒢.step.lt_k).2 hZ).trans X.gset_ΛF.subset
  exact ⟨h, isLocDomain_gset 𝒢.step.lt_k hZc, h.trans X.inner.sub, isCubeUnion_gset 𝒢.step.lt_k Z,
    fun x hx => X.inner.margin x (h hx)⟩

/-- **The potential of `Y` at a pair on `Z`**, zero if not `Y^∼ ⊆ Z`. -/
def Wp (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (q : PairOn (N := N) 𝒢.S (X.gs Z)) (Y : Finset (scaleGrid 𝒢.S n).Idx) :
    Potential 𝒢 :=
  if 𝒢.YIn (gset 𝒢.S n Y) (X.gs Z) then 𝒱.Vp 𝒢 𝒞 (gset 𝒢.S n Y) (restrictPairTo 𝒢.S (X.gs Z) (gset 𝒢.S n Y) q) else zeroPot 𝒢

/-- **A holomorphic family of representatives** of pairs on `Z` with one real part `U`. -/
structure RepFam (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (m : ℕ) (O : Set (Fin m → ℂ)) where
  isOpen : IsOpen O
  Br : ℝ
  hBr : 1 ≤ Br
  le_Br : Br ≤ 𝒢.Q.Br
  a₀ : ℝ
  a₁ : ℝ
  radii : X.Radii Br a₀ a₁
  U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N
  q : (Fin m → ℂ) → PairOn (N := N) 𝒢.S (X.gs Z)
  A' : (Fin m → ℂ) → XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ
  K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)
  ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S)
  p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)
  hA : AnalyticOnNhd ℂ A' O
  hK : AnalyticOnNhd ℂ K O
  hψ : AnalyticOnNhd ℂ ψ O
  hp : AnalyticOnNhd ℂ p O
  rep : ∀ z ∈ O, 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ (q z) U (A' z) (K z) (ψ z) (p z)
  /-- the restrictions of the pairs, with `U` as the real part, are arguments of the classes of the old terms -/
  args : ∀ z ∈ O, PairArgs 𝒢.OD 𝒞.T (X.gs Z) (q z) U

/-- The family of one representative. -/
def RepFam.one {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ}
    (hr : X.Radii Br a₀ a₁) {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p) (ha : PairArgs 𝒢.OD 𝒞.T (X.gs Z) q U) : X.RepFam Z 0 Set.univ where
  isOpen := isOpen_univ
  Br := Br
  hBr := hBr
  le_Br := hQ
  a₀ := a₀
  a₁ := a₁
  radii := hr
  U := U
  q := fun _ => q
  A' := fun _ => A'
  K := fun _ => K
  ψ := fun _ => ψ
  p := fun _ => p
  hA := analyticOnNhd_const
  hK := analyticOnNhd_const
  hψ := analyticOnNhd_const
  hp := analyticOnNhd_const
  rep := fun _ _ => h
  args := fun _ _ => ha

section Data

variable {X} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {O : Set (Fin m → ℂ)}

/-- The complex functions on `𝖻^*(Λ)`. -/
def fldSub (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) : Submodule ℂ 𝒢.Fld where
  carrier := {A | (∀ μ x, (μ, x) ∉ 𝒢.bs → A μ x = 0) ∧ ∀ μ x, A μ x ∈ G.lieCSubmodule hG}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => zero_mem _⟩
  add_mem' := fun {A B} hA hB => ⟨fun μ x h => by
    show A μ x + B μ x = 0
    rw [hA.1 μ x h, hB.1 μ x h, add_zero], fun μ x => add_mem (hA.2 μ x) (hB.2 μ x)⟩
  smul_mem' := fun c A hA => ⟨fun μ x h => by
    show c • A μ x = 0
    rw [hA.1 μ x h, smul_zero], fun μ x => Submodule.smul_mem _ c (hA.2 μ x)⟩

variable (f : X.RepFam Z m O) (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z)

/-- **The potential of a representative is continuous in `A`.** -/
theorem Vp_cont {z : Fin m → ℂ} (hz : z ∈ O) (hZC : 𝒢.ZCond (X.gs Z)) {Y : Set 𝒢.Tr} (hY : 𝒢.YIn Y (X.gs Z)) :
    ContinuousOn (𝒱.Vp 𝒢 𝒞 Y (restrictPairTo 𝒢.S (X.gs Z) Y (f.q z))).V {A | 𝒢.IsField 𝒞.g 𝔫.εf A} := by
  obtain ⟨e⟩ : Nonempty (fldSub 𝒢 ≃L[ℂ] (Fin (Module.finrank ℂ (fldSub 𝒢)) → ℂ)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  obtain ⟨Af, hAf⟩ : ∃ Af : (Fin (Module.finrank ℂ (fldSub 𝒢)) → ℂ) →L[ℂ] 𝒢.Fld,
    Af = (fldSub 𝒢).subtypeL.comp (e.symm : (Fin (Module.finrank ℂ (fldSub 𝒢)) → ℂ) →L[ℂ] fldSub 𝒢) := ⟨_, rfl⟩
  have hO' : IsOpen {v | 𝒞.g * ‖Af v‖ < 𝔫.εf} := isOpen_lt (continuous_const.mul Af.continuous.norm) continuous_const
  have h1 := (((𝒱.clauses 𝒢).2.2.1 𝒞 f.Br f.hBr f.le_Br f.a₀ f.a₁ (f.radii.loc f.hBr) (X.gs Z) hZC Y hY).2.1 _ _ hO' f.U
    (fun _ => f.q z) (fun _ => f.A' z) (fun _ => f.K z) (fun _ => f.ψ z) (fun _ => f.p z) (fun v => Af v) analyticOnNhd_const
    analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const (fun v _ => Af.analyticAt v) (fun _ _ => (f.args z hz).anti (subset_union_left.trans hY.2)) fun v hv =>
      ⟨f.rep z hz, by rw [hAf]; exact (e.symm v).2.1, fun μ x => by
        have h2 := (e.symm v).2.2 μ x
        rw [hAf]; exact (GaugeGroup.mem_lieCSubmodule hG).1 h2, hv⟩).1.continuousOn
  rw [continuousOn_iff_continuous_restrict] at h1 ⊢
  have h2 : ∀ A : {A | 𝒢.IsField 𝒞.g 𝔫.εf A}, A.1 ∈ fldSub 𝒢 := fun A =>
    ⟨A.2.supp, fun μ x => (GaugeGroup.mem_lieCSubmodule hG).2 (A.2.lieC μ x)⟩
  have h3 : ∀ A : {A | 𝒢.IsField 𝒞.g 𝔫.εf A}, Af (e ⟨A.1, h2 A⟩) = A.1 := fun A => by
    rw [hAf]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨A.1, h2 A⟩)
  have h4 : Continuous fun A : {A | 𝒢.IsField 𝒞.g 𝔫.εf A} => (⟨e ⟨A.1, h2 A⟩, by
      show 𝒞.g * ‖Af _‖ < _
      rw [h3]; exact A.2.small⟩ : {v | 𝒞.g * ‖Af v‖ < 𝔫.εf}) :=
    (e.continuous.comp (continuous_subtype_val.subtype_mk h2)).subtype_mk _
  refine (h1.comp h4).congr fun A => ?_
  exact congrArg _ (h3 A)

/-- **The data of a family of representatives.** -/
def RepFam.data : FluctData G 𝒢.S n X.ΛF 𝒢.bs O ℂ PEmpty.{1} κ E₀
    (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) (𝔫.εf / 𝒞.g) :=
  WalkFamilies.StepGeometry.data 𝒢 𝒢.step.lt_k 𝒞.g_pos X.εf_pos X.cut X.ΛF subset_rfl 𝔫.q O (fun Y z => X.Wp 𝒱 Z (f.q z) Y)
    (fun Y _ z hz B hB => by
      show (X.Wp 𝒱 Z (f.q z) Y).Bounds _ _ _ _ _ _
      unfold Wp
      split_ifs with hY
      · exact (((𝒱.clauses 𝒢).2.2.1 𝒞 f.Br f.hBr f.le_Br f.a₀ f.a₁ (f.radii.loc f.hBr) (X.gs Z) (X.zcond hZ hZc) _ hY).1
          _ _ _ _ _ _ (f.rep z hz) ((f.args z hz).anti (subset_union_left.trans hY.2)) B hB.1).1
      · have h1 := X.C₁₀_pos.le
        have h2 := X.εf_pos.le
        have h3 := X.hE
        refine ⟨?_, fun _ _ _ _ => rfl, fun _ _ => ?_, ?_⟩
        · show (0 : ℂ) = 1 / 2 * ∑ b, ∑ b', (0 : ℂ) + 0
          simp
        · exact (le_of_eq (norm_zero (E := Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ))).trans
            (by positivity)
        · exact (le_of_eq (norm_zero (E := ℂ))).trans (by positivity))
    (fun Y _ z hz => by
      show ContinuousOn (X.Wp 𝒱 Z (f.q z) Y).V _
      unfold Wp
      split_ifs with hY
      · exact (Vp_cont 𝒱 f hz (X.zcond hZ hZc) hY).mono fun A hA => hA.1
      · exact continuousOn_const)
    (fun Y _ A hA => by
      show AnalyticOnNhd ℂ (fun z => (X.Wp 𝒱 Z (f.q z) Y).V A) O
      unfold Wp
      split_ifs with hY
      · exact (((𝒱.clauses 𝒢).2.2.1 𝒞 f.Br f.hBr f.le_Br f.a₀ f.a₁ (f.radii.loc f.hBr) (X.gs Z) (X.zcond hZ hZc) _ hY).2.1
          m O f.isOpen f.U f.q f.A' f.K f.ψ f.p (fun _ => A) f.hA f.hK f.hψ f.hp analyticOnNhd_const
          (fun z hz => (f.args z hz).anti (subset_union_left.trans hY.2)) fun z hz => ⟨f.rep z hz, hA.1⟩).1
      · exact analyticOnNhd_const)

/-- The quadruple of the family at `z`. -/
def RepFam.quad (z : Fin m → ℂ) : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N := X.repQ (f.q z) f.U (f.K z) (f.ψ z) (f.p z)

/-- **The activity of `Z` at a family of representatives** (`def:fluctuation-activities`(v)). -/
def RepFam.val (z : Fin m → ℂ) : ℂ := X.A.actH (f.data 𝒱 hZ hZc) ∅ Z (f.quad z) z

/-- **(iii) on the space, and the holomorphy** of the activity along a family of representatives. -/
theorem RepFam.val_le : AnalyticOnNhd ℂ (f.val 𝒱 hZ hZc) O ∧
    ∀ z ∈ O, ‖f.val 𝒱 hZ hZc z‖ ≤ X.C₁₁ * 𝔫.εf * Real.exp (-(11 / 10 * κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := by
  by_cases hO : O.Nonempty
  swap
  · exact ⟨fun z hz => (hO ⟨z, hz⟩).elim, fun z hz => (hO ⟨z, hz⟩).elim⟩
  obtain ⟨z₀, hz₀⟩ := hO
  obtain ⟨hcond, h0, h1, h2⟩ := X.cond
  have hκ0 : 0 ≤ κ := (by unfold kappaL; norm_num : (0 : ℝ) ≤ kappaL).trans X.hκ
  have hs : 2 ^ 9 * epsH0 𝔫.cA E₀ (𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q) κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM)
      (𝔫.εf / 𝒞.g) ≤ 1 := by linarith only [h0, h1, h2]
  obtain ⟨w, hw⟩ : ∃ w : (Fin m → ℂ) → QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC),
    w = fun z => X.repW (f.q z) f.U (f.A' z) (f.K z) (f.ψ z) (f.p z) := ⟨_, rfl⟩
  have hwa : AnalyticOnNhd ℂ w O := fun z hz => by
    rw [hw]
    exact ((projQC hG).analyticAt _).comp (repQuad_family_analyticAt 𝒢.S n 𝔫.mw X.hmw X.hC f.q f.U f.A'
      ((f.isOpen.eventually_mem hz).mono fun t ht => (f.rep t ht).rep.rep) _ _ f.p (f.hA z hz)
      (restrK_analyticAt _ (f.hK z hz)) (restrψ_analyticAt _ (f.hψ z hz)) (f.hp z hz))
  obtain ⟨H1, H2⟩ := actH_le X.A (f.data 𝒱 hZ hZc) X.act hcond (U := X.Ur f.U)
    (X.Ur_mem (f.rep z₀ hz₀).rep.real_mem) X.bs_sub f.isOpen hZc (w := w) hwa
    (fun z hz => by rw [hw]; exact X.adm_repW hZ f.radii (f.rep z hz)) hs
  have e : ∀ z ∈ O, pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (w z) = f.quad z := fun z hz => by rw [hw]; exact X.pt_repW (f.rep z hz)
  refine ⟨H1.congr f.isOpen fun z hz => ?_, fun z hz => ?_⟩
  · show X.A.actH _ _ _ _ _ = X.A.actH _ _ _ _ _
    rw [e z hz]
  · unfold val
    rw [← e z hz]
    refine (H2 z hz).trans (mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (h0.trans (by linarith only [h0, h1])))
    have hd : 0 ≤ (scaleGrid 𝒢.S (n + 1)).d Z ∅ := Contracted.Grid.d_nonneg _ _
    have h3 : 0 ≤ κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅ := mul_nonneg hκ0 hd
    linarith only [h3]

/-! ### Gauge transformations with values in `G` -/

/-- The pairs of the activities are formed with domains `Y` with `Y^∼ ⊆ Z`. -/
lemma yIn_of_covers {Y : Finset (scaleGrid 𝒢.S n).Idx} {Z₀ : Finset (scaleGrid 𝒢.S n).Idx}
    (hY : (scaleGrid 𝒢.S n).Conn Y) (hYZ : Y ⊆ Z₀) (hZ₀ : coarseSet 𝒢.S 𝒢.step.lt_k Z₀ ⊆ Z) :
    𝒢.YIn (gset 𝒢.S n Y) (X.gs Z) :=
  ⟨isLocDomain_gset 𝒢.step.lt_k.le hY, (tilde_gset_sub 𝒢.step.lt_k Y).trans
    ((gset_subset_iff 𝒢.step.lt_k).2 ((prime_mono (tilde_mono (tilde_mono hYZ))).trans hZ₀))⟩

/-- **The integrands of two data without marked factors agree** at `Ad_uB` and `B`, if the potentials of the domains `Y`
with `Y^∼ ⊆ Z` do at the real fields. -/
lemma actTerm_gauge {Pr₁ Pr₂ : Type*} [NormedAddCommGroup Pr₁] [NormedSpace ℂ Pr₁] [NormedAddCommGroup Pr₂] [NormedSpace ℂ Pr₂]
    {O₁ : Set Pr₁} {O₂ : Set Pr₂} {E₁ E₂ ε₁ ε₂ t₁ t₂ : ℝ} (d₁ : FluctData G 𝒢.S n X.ΛF 𝒢.bs O₁ ℂ PEmpty.{1} κ E₁ ε₁ t₁)
    (d₂ : FluctData G 𝒢.S n X.ΛF 𝒢.bs O₂ ℂ PEmpty.{1} κ E₂ ε₂ t₂)
    (hχ₁ : d₁.χ = fun b X' => X.cut.χ b (𝒞.g * ‖X'‖)) (hχ₂ : d₂.χ = fun b X' => X.cut.χ b (𝒞.g * ‖X'‖))
    {u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) {z₁ : Pr₁}
    {z₂ : Pr₂} (hV : ∀ Y, 𝒢.YIn (gset 𝒢.S n Y) (X.gs Z) → ∀ B, 𝒢.IsRealField 𝒞.g 𝔫.εf B →
      d₁.V Y z₁ (𝒢.adField u B) = d₂.V Y z₂ B)
    {p : Finset (Finset (scaleGrid 𝒢.S n).Idx) × Finset (Bd 𝒢.S n)} (hp : p ∈ d₁.pairs 𝒢.step.lt_k ∅ Z) (B : 𝒢.Fld)
    (hB : ∀ μ y, B μ y ∈ G.lie) :
    d₁.actTerm ∅ z₁ p.1 (d₁.cutF ∅ p.1 p.2) (𝒢.adField u B) = d₂.actTerm ∅ z₂ p.1 (d₂.cutF ∅ p.1 p.2) B := by
  obtain ⟨hD, -, -, hcov⟩ := (Finset.mem_filter.1 hp).2
  have hn : ∀ μ y, ‖𝒢.adField u B μ y‖ = ‖B μ y‖ := fun μ y => SmallPlaquettes.norm_Ad_unitary G (hu _) _
  have hY0 : ∀ D, d₁.Y0 ∅ D = d₂.Y0 ∅ D := fun D => rfl
  have hc : d₁.cutF ∅ p.1 p.2 (𝒢.adField u B) = d₂.cutF ∅ p.1 p.2 B := by
    unfold FluctData.cutF
    rw [hχ₁, hχ₂, hY0]
    simp only [hn]
  unfold FluctData.actTerm
  rw [hc]
  by_cases h0 : d₂.cutF ∅ p.1 p.2 B = 0
  · rw [h0, zero_smul, zero_smul]
  refine congrArg (d₂.cutF ∅ p.1 p.2 B • ·) (congrArg₂ (· • ·) (Finset.prod_congr rfl fun Y hY => ?_) rfl)
  -- the field is small on the bonds of `Y_0`
  have hsm : ∀ b ∈ S₀ 𝒢.S n 𝒢.bs (d₂.Y0 ∅ p.1), ‖B b.1 b.2‖ < 𝔫.εf / 𝒞.g := fun b hb => by
    by_contra hlt
    refine h0 ?_
    unfold FluctData.cutF
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) (by
      rw [hχ₂]
      refine X.cut.zero b _ ?_
      have h1 := not_lt.1 hlt
      rwa [div_le_iff₀ 𝒞.g_pos, mul_comm] at h1), zero_mul, Complex.ofReal_zero]
  have hYs : Y ⊆ d₂.Y0 ∅ p.1 := fun c hc => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩)
  have hSY : S₀ 𝒢.S n 𝒢.bs Y ⊆ S₀ 𝒢.S n 𝒢.bs (d₂.Y0 ∅ p.1) := fun b hb =>
    ⟨hb.1, (gset_subset_iff 𝒢.step.lt_k.le).2 hYs hb.2.1, (gset_subset_iff 𝒢.step.lt_k.le).2 hYs hb.2.2⟩
  have hcut : 𝒢.IsRealField 𝒞.g 𝔫.εf (WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) B) := by
    refine real_of_lt 𝒞.g_pos X.εf_pos (fun μ y => ?_) (fun μ y h => ite_eq_right fun h' => h h'.1) fun μ y => ?_
    · unfold WalkFamilies.cut; split_ifs
      · exact hB μ y
      · exact G.zero_mem_lie
    · unfold WalkFamilies.cut; split_ifs with h
      · exact hsm (μ, y) (hSY h)
      · rw [norm_zero]; exact div_pos X.εf_pos 𝒞.g_pos
  have hcomm : WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) (𝒢.adField u B) =
      𝒢.adField u (WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) B) := by
    funext μ y
    unfold WalkFamilies.cut
    show (if _ then Ad _ (B μ y) else 0) = Ad _ (if _ then B μ y else 0)
    split_ifs
    · rfl
    · exact (map_zero (RelativeAverage.AdL _)).symm
  rw [hcomm, hV Y (yIn_of_covers (hD Y hY).1 (hYs.trans Finset.subset_union_left) hcov.1) _ hcut]

omit [NeZero N] in
lemma formValue_gaugePair {S : SeqDom} {W : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S W)
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hb : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S W)) :
    formValue S W (gaugePair S u q).2 μ x = Ad (u x) (formValue S W q.2 μ x) := by
  exact dite_eq_left hb

omit [NeZero N] in
lemma currentPair_values (hG : G.LieInput) {S : SeqDom} {W : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hb : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S W)) :
    pairConfig S (currentPair S hG W U) μ x = U μ x ∧
      formValue S W (currentPair S hG W U).2 μ x = current (PairConcrete.aC S) hG U μ x := by
  constructor
  · show supportedConfigValue S (RetainedSmallField.fineSet S W) _ μ x = _
    unfold supportedConfigValue
    rw [dite_eq_left hb]
    rfl
  · unfold formValue
    rw [dite_eq_left hb]
    rfl

/-- The six plaquettes of an interior bond of `Z^-`. -/
lemma Zm_interior (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) {μ : Fin 4} {x : Site (SequenceAverages.N0 𝒢.S)}
    (hx : ∀ ν, ν ≠ μ → LatticePaths.PlaqIn (X.A.Zm Z) ν μ x ∧ LatticePaths.PlaqIn (X.A.Zm Z) ν μ (x - unit _ ν)) :
    IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ x :=
  isInteriorBond_of_six fun ν hν => by
    obtain ⟨h1, h2⟩ := hx ν hν
    exact ⟨⟨X.Zm_fine Z h1.1, X.Zm_fine Z h1.2.1, X.Zm_fine Z h1.2.2.1, X.Zm_fine Z h1.2.2.2⟩,
      ⟨X.Zm_fine Z h2.1, X.Zm_fine Z h2.2.1, X.Zm_fine Z h2.2.2.1, X.Zm_fine Z h2.2.2.2⟩⟩

/-- **The activities at a pair and at its transform** by a gauge transformation with values in `G` agree, whatever
representatives are chosen, if the old terms are invariant, or the pair is real, or the transformation is trivial. -/
theorem RepFam.val_gauge {m₂ : ℕ} {O₂ : Set (Fin m₂ → ℂ)} (f₂ : X.RepFam Z m₂ O₂) {z : Fin m → ℂ} (hz : z ∈ O) {z₂ : Fin m₂ → ℂ}
    (hz₂ : z₂ ∈ O₂) {u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    (hinv : ((∀ j, (𝒞.T j).IsInvariant) ∨ 𝒢.PairReal (f.q z)) ∨ ∀ x, u x = 1)
    (h : f₂.q z₂ = gaugePair 𝒢.S u (f.q z)) : f₂.val 𝒱 hZ hZc z₂ = f.val 𝒱 hZ hZc z := by
  have r₁ := f.rep z hz
  have r₂ := f₂.rep z₂ hz₂
  -- the transform of the first quadruple and the second one represent the same pair
  have hs : X.A.SamePair Z ((f.quad z).gauge u) (f₂.quad z₂) := by
    have k₁ := X.ok_rep r₁
    refine ⟨⟨fun μ x => ?_, fun μ ν x => ?_⟩, X.ok_rep r₂, admissible_QGamXT_gauge hG X.lieC hu (X.adm_rep hZ f.radii r₁).1,
      (X.adm_rep hZ f₂.radii r₂).1, fun μ x h1 h2 => ?_, fun μ x hx => ?_⟩
    · exact G.complexified.mul_mem (G.complexified.mul_mem (X.lieC (hu _)) (k₁.1 μ x)) (G.complexified.inv_mem (X.lieC (hu _)))
    · exact (congrArg (Ad (u x)) (k₁.2 μ ν x)).trans (map_neg (RelativeAverage.AdL (u x)) _)
    · exact (congrFun (congrFun (congrArg (pairConfig 𝒢.S) h) μ) x).trans
        (pairConfig_gaugePair (S := 𝒢.S) (f.q z) u (c := (μ, x)) ⟨X.Zm_fine Z h1, X.Zm_fine Z h2⟩)
    · have hI := X.Zm_interior Z hx
      have e1 := X.J_rep r₁ hI
      have e2 := X.J_rep r₂ hI
      have e3 : formValue 𝒢.S (X.gs Z) (f₂.q z₂).2 μ x = Ad (u x) (formValue 𝒢.S (X.gs Z) (f.q z).2 μ x) := by
        rw [h]; exact formValue_gaugePair (S := 𝒢.S) (f.q z) u hI.1
      exact e2.trans (e3.trans ((congrArg (Ad (u x)) e1).symm.trans
        (congrFun (congrFun (CoreLean.WalkFamilies.J_gauge (f.quad z) u) μ) x).symm))
  refine (actH_pair X.hRX hs X.bs_sub (f₂.data 𝒱 hZ hZc) ∅ z₂).trans ?_
  refine actH_gauge X.A (X.adm_rep hZ f.radii r₁).1 X.lieC hu X.bs_sub (f₂.data 𝒱 hZ hZc) (f.data 𝒱 hZ hZc) rfl
    fun p hp B hB => actTerm_gauge (Z := Z) (X := X) _ _ rfl rfl hu (fun Y hY B' hB' => ?_) hp B hB
  show (X.Wp 𝒱 Z (f₂.q z₂) Y).V _ = (X.Wp 𝒱 Z (f.q z) Y).V B'
  unfold Wp
  rw [ite_eq_left hY, ite_eq_left hY, h]
  rcases hinv with hinv | h1
  swap
  · obtain rfl : u = fun _ => 1 := funext h1
    have e : 𝒢.adField (fun _ => 1) B' = B' := by
      funext μ y
      show Ad 1 (B' μ y) = B' μ y
      simp [Ad]
    rw [e, gaugePair_one]
  exact ((((𝒱.clauses 𝒢).2.2.1 𝒞 f.Br f.hBr f.le_Br f.a₀ f.a₁ (f.radii.loc f.hBr) (X.gs Z) (X.zcond hZ hZc) _ hY).1
    _ _ _ _ _ _ r₁ ((f.args z hz).anti (subset_union_left.trans hY.2)) B' hB'.1).2.2.1 hinv u hu (hB'.1.adField hu X.lieC)).1

end Data

/-! ### The function of the pair -/

section Pair

variable {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z)

/-- A representative of a pair which `u`, with values in `G`, maps to `q'`; the transformation is trivial if the old terms are not
invariant at all pairs. -/
structure PairDat (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (q' : PairOn (N := N) 𝒢.S (X.gs Z)) where
  f : X.RepFam Z 0 Set.univ
  u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ
  hu : ∀ x, u x ∈ G.carrier
  rel : gaugePair 𝒢.S u (f.q 0) = q'
  inv : (∀ j, (𝒞.T j).IsInvariant) ∨ ∀ x, u x = 1

/-- **The activity `𝖧(Z; q')` at a pair** (`thm:fluctuation-integral`(ii)). -/
def Hp (q' : PairOn (N := N) 𝒢.S (X.gs Z)) : ℂ :=
  if h : Nonempty (X.PairDat Z q') then h.some.f.val 𝒱 hZ hZc 0 else 0

omit [NeZero N] in
lemma gaugePair_left {S : SeqDom} {W : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S W)
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    gaugePair S (fun x => (u x)⁻¹) (gaugePair S u q) = q := by
  rw [gaugePair_gaugePair]
  simp only [inv_mul_cancel]
  exact gaugePair_one q

/-- **The value of `𝖧(Z; ·)`** at the transform of a pair with a representative. -/
theorem Hp_eq {m : ℕ} {O : Set (Fin m → ℂ)} (f : X.RepFam Z m O) {z : Fin m → ℂ} (hz : z ∈ O)
    {u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    (hinv : (∀ j, (𝒞.T j).IsInvariant) ∨ ∀ x, u x = 1) :
    X.Hp 𝒱 hZ hZc (gaugePair 𝒢.S u (f.q z)) = f.val 𝒱 hZ hZc z := by
  have h : Nonempty (X.PairDat Z (gaugePair 𝒢.S u (f.q z))) :=
    ⟨⟨FluctStep.RepFam.one X f.hBr f.le_Br f.radii (f.rep z hz) (f.args z hz), u, hu, rfl, hinv⟩⟩
  rw [Hp, dite_eq_left h]
  refine RepFam.val_gauge 𝒱 f hZ hZc h.some.f hz (mem_univ _) (u := fun x => (h.some.u x)⁻¹ * u x)
    (fun x => G.carrier.mul_mem (G.carrier.inv_mem (h.some.hu x)) (hu x)) ?_ ?_
  · rcases hinv with hi | h1
    · exact .inl (.inl hi)
    · exact h.some.inv.imp .inl fun h2 x => by rw [h1 x, h2 x, _root_.inv_one, one_mul]
  have e := gaugePair_left (h.some.f.q 0) h.some.u
  rw [h.some.rel, gaugePair_gaugePair] at e
  exact e.symm

/-- The value at a pair with a representative. -/
theorem Hp_rep {m : ℕ} {O : Set (Fin m → ℂ)} (f : X.RepFam Z m O) {z : Fin m → ℂ} (hz : z ∈ O) :
    X.Hp 𝒱 hZ hZc (f.q z) = f.val 𝒱 hZ hZc z := by
  have h := X.Hp_eq 𝒱 hZ hZc f hz (u := fun _ => 1) (fun _ => G.carrier.one_mem) (.inr fun _ => rfl)
  rwa [gaugePair_one] at h

/-- **`𝖧(Z; ·)` is invariant under the gauge transformations with values in `G`**, if the old terms are invariant at all pairs. -/
theorem Hp_gauge (hi : ∀ j, (𝒞.T j).IsInvariant) (q' : PairOn (N := N) 𝒢.S (X.gs Z)) {w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) : X.Hp 𝒱 hZ hZc (gaugePair 𝒢.S w q') = X.Hp 𝒱 hZ hZc q' := by
  by_cases h : Nonempty (X.PairDat Z q')
  · obtain ⟨d⟩ := h
    have h1 := X.Hp_eq 𝒱 hZ hZc d.f (mem_univ 0) (u := fun x => w x * d.u x) (fun x => G.carrier.mul_mem (hw x) (d.hu x)) (.inl hi)
    have h2 := X.Hp_eq 𝒱 hZ hZc d.f (mem_univ 0) d.hu (.inl hi)
    rw [← gaugePair_gaugePair, d.rel] at h1
    rw [d.rel] at h2
    exact h1.trans h2.symm
  · have h' : ¬ Nonempty (X.PairDat Z (gaugePair 𝒢.S w q')) := fun ⟨d⟩ => h ⟨⟨d.f, fun x => (w x)⁻¹ * d.u x,
      fun x => G.carrier.mul_mem (G.carrier.inv_mem (hw x)) (d.hu x), by
        rw [← gaugePair_gaugePair, d.rel, gaugePair_left], .inl hi⟩⟩
    rw [Hp, Hp, dite_eq_right h, dite_eq_right h']

/-- **`𝖧(Z; ·)` takes the same value at a real pair and at its transform** with values in `G`, if both have representatives with arguments of
the classes. -/
theorem Hp_gauge_real {m m₂ : ℕ} {O : Set (Fin m → ℂ)} {O₂ : Set (Fin m₂ → ℂ)} (f : X.RepFam Z m O) (f₂ : X.RepFam Z m₂ O₂) {z : Fin m → ℂ}
    (hz : z ∈ O) {z₂ : Fin m₂ → ℂ} (hz₂ : z₂ ∈ O₂) (hq : 𝒢.PairReal (f.q z)) {w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) (h : f₂.q z₂ = gaugePair 𝒢.S w (f.q z)) : X.Hp 𝒱 hZ hZc (f₂.q z₂) = X.Hp 𝒱 hZ hZc (f.q z) := by
  rw [X.Hp_rep 𝒱 hZ hZc f hz, X.Hp_rep 𝒱 hZ hZc f₂ hz₂]
  exact RepFam.val_gauge 𝒱 f hZ hZc f₂ hz hz₂ hw (.inl (.inr hq)) h

/-- **(iii) on the space**: `|𝖧(Z; q)| ≤ C₁₁ε^fe^{-(1 + δ_L)κd_{n+1}(Z)}`. -/
theorem Hp_le (q' : PairOn (N := N) 𝒢.S (X.gs Z)) :
    ‖X.Hp 𝒱 hZ hZc q'‖ ≤ X.C₁₁ * 𝔫.εf * Real.exp (-(11 / 10 * κ * (scaleGrid 𝒢.S (n + 1)).d Z ∅)) := by
  unfold Hp
  split_ifs with h
  · exact (RepFam.val_le 𝒱 h.some.f hZ hZc).2 0 (mem_univ _)
  · rw [norm_zero]
    obtain ⟨-, h0, h1, -⟩ := X.cond
    exact mul_nonneg ((mul_nonneg (by norm_num) h0).trans h1) (Real.exp_pos _).le

/-- **The holomorphy of `𝖧(Z; ·)`** along the families of representatives with one real part. -/
theorem Hp_holo {m : ℕ} {O : Set (Fin m → ℂ)} (f : X.RepFam Z m O) : AnalyticOnNhd ℂ (fun z => X.Hp 𝒱 hZ hZc (f.q z)) O :=
  (RepFam.val_le 𝒱 f hZ hZc).1.congr f.isOpen fun _ hz => (X.Hp_rep 𝒱 hZ hZc f hz).symm

/-- **The value at the background**: if the restriction of `(U_{n+1}, J(U_{n+1}))` to `Z`, with `A' = 0`, is a representative
of the space, the value of `𝖧(Z; ·)` at it is the activity of (i). -/
theorem Hp_bg {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hr : X.Radii Br a₀ a₁)
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ (𝒢.bg (X.gs Z)) U 0 K ψ p) : X.Hp 𝒱 hZ hZc (𝒢.bg (X.gs Z)) = X.H 𝒱 Z := by
  have ha : PairArgs 𝒢.OD 𝒞.T (X.gs Z) (𝒢.bg (X.gs Z)) U := by
    obtain rfl : U = RetainedVariational.restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) 𝒢.D.U := funext fun b => by
      have h1 := h.rep.rep b
      rw [Pi.zero_apply, smul_zero, expU_zero, one_mul] at h1
      exact h1.symm
    exact X.bgArgs.pair subset_rfl
  have h1 := X.Hp_rep 𝒱 hZ hZc (RepFam.one X hBr hQ hr h ha) (mem_univ 0)
  refine h1.trans ?_
  have hUG : ∀ μ x, 𝒢.D.U μ x ∈ G.carrier := 𝒢.D.U_G
  have hqb : X.qBg = ⟨𝒢.D.U, 0, 0, current (PairConcrete.aC 𝒢.S) hG 𝒢.D.U⟩ :=
    pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG hUG
  have hs : X.A.SamePair Z X.qBg (X.repQ (𝒢.bg (X.gs Z)) U K ψ p) := by
    refine ⟨?_, X.ok_rep h, ?_, (X.adm_rep hZ hr h).1, fun μ x h1 h2 => ?_, fun μ x hx => ?_⟩
    · rw [hqb]; exact ⟨fun μ x => X.lieC (hUG μ x), fun _ _ _ => neg_zero.symm⟩
    · have h2 := X.adm Z 1 1 (by rw [norm_one, one_mul]; exact one_le_pow₀ X.one_le_M)
      rwa [mixW_one] at h2
    · rw [hqb]
      exact (currentPair_values hG (S := 𝒢.S) 𝒢.D.U (W := X.gs Z) ⟨X.Zm_fine Z h1, X.Zm_fine Z h2⟩).1
    · have hI := X.Zm_interior Z hx
      rw [hqb]
      exact ((X.J_rep h hI).trans (currentPair_values hG (S := 𝒢.S) 𝒢.D.U (W := X.gs Z) hI.1).2).trans
        (congrFun (congrFun (quad_J (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.D.U
          (current (PairConcrete.aC 𝒢.S) hG 𝒢.D.U)) μ) x).symm
  refine actH_pair_two X.hRX hs X.bs_sub (X.dBg 𝒱) (RepFam.data 𝒱 (RepFam.one X hBr hQ hr h ha) hZ hZc) rfl
    (fun q' hq' B hB => ?_) |>.symm
  have e : 𝒢.adField (fun _ => 1) B = B := by
    funext μ y
    show Ad 1 (B μ y) = B μ y
    simp [Ad]
  have h3 := actTerm_gauge (Z := Z) (X := X) (X.dBg 𝒱) (RepFam.data 𝒱 (RepFam.one X hBr hQ hr h ha) hZ hZc) rfl rfl (z₁ := 0)
    (z₂ := 0) (u := fun _ => 1) (fun _ => G.carrier.one_mem) (fun Y hY B' hB' => ?_) hq' B hB
  · rw [e] at h3; exact h3
  · show (𝒱.Vb 𝒢 𝒞 (gset 𝒢.S n Y)).V (𝒢.adField (fun _ => 1) B') = (X.Wp 𝒱 Z (𝒢.bg (X.gs Z)) Y).V B'
    have e' : 𝒢.adField (fun _ => 1) B' = B' := by
      funext μ y
      show Ad 1 (B' μ y) = B' μ y
      simp [Ad]
    have h4 := ((𝒱.clauses 𝒢).2.2.1 𝒞 Br hBr hQ a₀ a₁ (hr.loc hBr) (X.gs Z) (X.zcond hZ hZc) _ hY).2.2 U K ψ p h (ha.anti (subset_union_left.trans hY.2)) B' hB'
    have hYZ : gset 𝒢.S n Y ⊆ X.gs Z := subset_union_left.trans hY.2
    unfold Wp
    rw [e', ite_eq_left hY, show restrictPairTo 𝒢.S (X.gs Z) (gset 𝒢.S n Y) (𝒢.bg (X.gs Z)) = 𝒢.bg (gset 𝒢.S n Y) from
      restrictPairTo_currentPair hG hYZ 𝒢.D.U]
    exact h4.symm

end Pair

end FluctStep

end WalkFamilies
end CoreLean
