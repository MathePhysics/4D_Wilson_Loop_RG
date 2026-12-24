/-
`thm:small-field`(ii) for `G` on the torus, the tools: the trace, the pairings, the transpose with respect to a
nondegenerate pairing (by a dual basis), and the constraint term `Q^*𝖺Q` of `1`-forms.

* `ntr_analyticAt`, `wpair_analyticAt`, `transpose_analyticAt`;
* `constraintOp_analyticAt_torus`.
-/
module

public import CoreLean.SFAnalyticGp

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFAnalytic

open ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

lemma ntr_analyticAt {Z : P → Mat} {p₀ : P} (hZ : AnalyticAt ℂ Z p₀) : AnalyticAt ℂ (fun p => ntr (Z p)) p₀ := by
  have hT : AnalyticAt ℂ (fun p => (Z p).trace) p₀ :=
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin N) ℂ ℂ)).analyticAt _ |>.comp_of_eq hZ rfl
  simp only [ntr]
  exact hT.fun_const_smul (c := ((N : ℂ))⁻¹) |>.congr (Filter.Eventually.of_forall fun p => by simp [smul_eq_mul])

lemma wpair_analyticAt {ι : Type*} [Fintype ι] (w : ι → ℂ) {f g : P → ι → Mat} {p₀ : P}
    (hf : AnalyticAt ℂ f p₀) (hg : AnalyticAt ℂ g p₀) : AnalyticAt ℂ (fun p => wpair w (f p) (g p)) p₀ := by
  simp only [wpair_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hfi : AnalyticAt ℂ (fun p => f p i) p₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => Mat) i).analyticAt _).comp_of_eq hf rfl
  have hgi : AnalyticAt ℂ (fun p => g p i) p₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => Mat) i).analyticAt _).comp_of_eq hg rfl
  exact (ntr_analyticAt (hfi.fun_mul hgi)).fun_const_smul (c := w i) |>.congr
    (Filter.Eventually.of_forall fun p => by simp [smul_eq_mul])

/-- **The transpose of an analytic family with respect to a nondegenerate pairing is analytic.** -/
lemma transpose_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] (BE : LinearMap.BilinForm ℂ E) (hE : BE.Nondegenerate) (w : ι → ℂ)
    {T : P → E →ₗ[ℂ] (ι → Mat)} {p₀ : P} (hT : ∀ v, AnalyticAt ℂ (fun p => T p v) p₀)
    {μ : P → ι → Mat} (hμ : AnalyticAt ℂ μ p₀) :
    AnalyticAt ℂ (fun p => transpose BE (wpair w) hE (T p) (μ p)) p₀ := by
  let b := Module.finBasis ℂ E
  let db := BE.dualBasis hE b
  have e : ∀ p, transpose BE (wpair w) hE (T p) (μ p) = ∑ j, wpair w (μ p) (T p (b j)) • db j := by
    intro p
    set y := transpose BE (wpair w) hE (T p) (μ p)
    have hy : ∀ j, BE y (b j) = wpair w (μ p) (T p (b j)) := fun j => transpose_spec _ _ _ _ _ _
    conv_lhs => rw [← db.sum_repr y]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← hy j]
    have : BE y (b j) = ∑ i, db.repr y i * BE (db i) (b j) := by
      conv_lhs => rw [← db.sum_repr y]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [this]
    have hd : ∀ i, BE (db i) (b j) = if j = i then 1 else 0 := fun i =>
      LinearMap.BilinForm.apply_dualBasis_left hE b i j
    simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [e]
  exact Finset.analyticAt_fun_sum _ fun j _ => (wpair_analyticAt w hμ (hT (b j))).smul analyticAt_const

end SFAnalytic

namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths AxialStraightLattice
  AxialReference BoxGeometry CompressedInverse ConcretePairing SFAnalytic

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The vector constraint is analytic where its average is analytic. Its
transpose uses the fixed physical bilinear pairings. -/
theorem constraintOp_analyticAt_of_average [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : E → Config N NF} {p₀ : E}
    (hQ : ∀ A : Form1 N NF, AnalyticAt ℂ (fun p => SequenceAverages.Qseq S (fun _ => True)
      (fun W => LogM (W : Mat)) (U p) A) p₀) (aa : ℂ) (A : Form1 N NF) :
    AnalyticAt ℂ (fun p => SequenceAverages.constraintOp S (fun _ => True)
      (fun W => LogM (W : Mat)) (U p) aa A) p₀ := by
  unfold SequenceAverages.constraintOp SequenceAverages.QseqStar
  simp only [LinearMap.comp_apply]
  refine transpose_analyticAt _ _ _ hQ ?_
  refine analyticAt_pi_iff.2 fun b => ?_
  simp only [mulW, LinearMap.coe_mk, AddHom.coe_mk]
  exact (analyticAt_pi_iff.1 (hQ A) b).fun_const_smul

/-- **The constraint term `Q^*𝖺Q(e^{iX})A` is analytic** at every regular `X₀` with `α₁L` small, on the torus. -/
theorem constraintOp_analyticAt_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X₀ : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X₀ α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c)
      (aa : ℂ) (A : Fin 4 → Site NF → Mat),
      AnalyticAt ℂ (fun X => SequenceAverages.constraintOp S (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) aa A)
        X₀ := by
  obtain ⟨c, hc, hQ⟩ := Qseq_analyticAt_torus h₀ hh₀ G hGc hN
  refine ⟨c, hc, fun S hSL hRM hn X₀ α₁ hX hα0 hαc aa A => ?_⟩
  subst hSL
  have hQv : ∀ v : Fin 4 → Site NF → Mat, AnalyticAt ℂ (fun X => SequenceAverages.Qseq S (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) v) X₀ := fun v => analyticAt_pi_iff.2 fun cb => hQ S rfl hRM hn hX hα0 hαc v cb
  exact constraintOp_analyticAt_of_average S hQv aa A

end SFBounds

namespace SFAnalytic

section Hessian

open SFBounds SFBox

variable {N : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma plaq_cfgX_analyticAt (X₀ : Fin 4 → Site n → Mat) (μ ν : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun X : Fin 4 → Site n → Mat => ((plaq (cfgX X) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) X₀ :=
  RelativeAverage.hol_analyticAt (fun X => cfgX X) (fun μ z => cfgX_analyticAt X₀ μ z) _

lemma reW_analyticAt {W : P → (Matrix (Fin N) (Fin N) ℂ)ˣ} {p₀ : P}
    (hW : AnalyticAt ℂ (fun p => ((W p : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) p₀) :
    AnalyticAt ℂ (fun p => reW (W p)) p₀ := by
  simp only [reW]
  exact (hW.add (RelativeAverage.inv_analyticAt hW)).fun_const_smul

lemma imW_analyticAt {W : P → (Matrix (Fin N) (Fin N) ℂ)ˣ} {p₀ : P}
    (hW : AnalyticAt ℂ (fun p => ((W p : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) p₀) :
    AnalyticAt ℂ (fun p => imW (W p)) p₀ := by
  simp only [imW]
  exact (hW.sub (RelativeAverage.inv_analyticAt hW)).fun_const_smul

lemma brk_analyticAt {Y Z : P → Mat} {p₀ : P} (hY : AnalyticAt ℂ Y p₀) (hZ : AnalyticAt ℂ Z p₀) :
    AnalyticAt ℂ (fun p => brk (Y p) (Z p)) p₀ := by
  simp only [brk]; exact (hY.fun_mul hZ).sub (hZ.fun_mul hY)

lemma commPBil_analyticAt {B B' : P → Fin 4 → Mat} {p₀ : P} (hB : ∀ k, AnalyticAt ℂ (fun p => B p k) p₀)
    (hB' : ∀ k, AnalyticAt ℂ (fun p => B' p k) p₀) : AnalyticAt ℂ (fun p => commPBil (B p) (B' p)) p₀ := by
  simp only [commPBil, plaqPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have t : ∀ k l, AnalyticAt ℂ (fun p => brk (B p k) (B' p l) + brk (B' p k) (B p l)) p₀ := fun k l =>
    (brk_analyticAt (hB k) (hB' l)).fun_add (brk_analyticAt (hB' k) (hB l))
  exact ((t 2 3).fun_add ((t 2 0).fun_add ((t 2 1).fun_add ((t 3 0).fun_add ((t 3 1).fun_add
    (t 0 1)))))).fun_const_smul

lemma D1_analyticAt_of_links (a : ℂ) {U : P → Config N n} {p₀ : P}
    (hU : ∀ μ x, AnalyticAt ℂ (fun p => (U p μ x : Mat)) p₀)
    (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => D1 a (U p) A μ ν x) p₀ := by
  simp only [D1]
  exact (Dfw_analyticAt_of_links (f := fun _ => A ν) a hU (fun _ => analyticAt_const) μ x).sub
    (Dfw_analyticAt_of_links (f := fun _ => A μ) a hU (fun _ => analyticAt_const) ν x)

lemma D1_cfgX_analyticAt (a : ℂ) {X₀ : Fin 4 → Site n → Mat} (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun X : Fin 4 → Site n → Mat => D1 a (cfgX X) A μ ν x) X₀ :=
  D1_analyticAt_of_links a (cfgX_analyticAt X₀) A μ ν x

lemma pexp_analyticAt_of_links {U : P → Config N n} {p₀ : P}
    (hU : ∀ μ x, AnalyticAt ℂ (fun p => (U p μ x : Mat)) p₀)
    (A : Form1 N n) (μ ν : Fin 4) (x : Site n) (k : Fin 4) :
    AnalyticAt ℂ (fun p => pexp A (U p) μ ν x k) p₀ := by
  fin_cases k
  · exact analyticAt_const
  · exact Ad_analyticAt (hU μ x) analyticAt_const
  · exact Ad_analyticAt (hU ν x) analyticAt_const
  · exact analyticAt_const

lemma pexp_cfgX_analyticAt {X₀ : Fin 4 → Site n → Mat} (A : Form1 N n) (μ ν : Fin 4) (x : Site n) (k : Fin 4) :
    AnalyticAt ℂ (fun X : Fin 4 → Site n → Mat => pexp A (cfgX X) μ ν x k) X₀ :=
  pexp_analyticAt_of_links (cfgX_analyticAt X₀) A μ ν x k

/-- **`β(A, B)` is analytic in the field** for fixed `A`, `B`. -/
lemma hessBil_analyticAt_of_links (a : ℂ) {U : P → Config N n} {p₀ : P}
    (hU : ∀ μ x, AnalyticAt ℂ (fun p => (U p μ x : Mat)) p₀) (A B : Form1 N n) :
    AnalyticAt ℂ (fun p => hessBil a A B (U p)) p₀ := by
  unfold hessBil
  refine Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun μ _ =>
    Finset.analyticAt_fun_sum _ fun ν _ => ?_
  split_ifs
  · unfold hessTermBil
    have hpla : AnalyticAt ℂ (fun p => (plaq (U p) μ ν x : Mat)) p₀ :=
      RelativeAverage.hol_analyticAt U hU _
    have hA := D1_analyticAt_of_links a hU A μ ν x
    have hB := D1_analyticAt_of_links a hU B μ ν x
    refine AnalyticAt.fun_add ?_ ?_
    · refine analyticAt_const.fun_mul (ntr_analyticAt ?_)
      refine AnalyticAt.fun_mul ?_ ((reW_analyticAt hpla).sub analyticAt_const)
      exact ((hA.fun_mul hB).fun_add (hB.fun_mul hA)).fun_const_smul
    · refine analyticAt_const.fun_mul (ntr_analyticAt ?_)
      exact (commPBil_analyticAt (pexp_analyticAt_of_links hU A μ ν x)
        (pexp_analyticAt_of_links hU B μ ν x)).fun_mul (imW_analyticAt hpla)
  · exact analyticAt_const

lemma hessBil_cfgX_analyticAt (a : ℂ) {X₀ : Fin 4 → Site n → Mat} (A B : Form1 N n) :
    AnalyticAt ℂ (fun X : Fin 4 → Site n → Mat => hessBil a A B (cfgX X)) X₀ :=
  hessBil_analyticAt_of_links a (cfgX_analyticAt X₀) A B

end Hessian

section HessOp

open SFBounds SFBox

variable {N : ℕ} {n : ℕ} [NeZero n]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Δ'(U)` in a basis of `𝔤^c`**: `(Δ'A)_μ(x) = Σ_k a^{-4}β(A, δ_{μ,x}e_k)·tr^{-1}(e_k^*)`. -/
lemma hessOp'_basis [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (a : ℂ) (U : Config N n) (A : Form1 N n)
    (μ : Fin 4) (x : Site n) :
    hessOp' a hG U A μ x = ∑ k, ((a ^ 4)⁻¹ * hessBil a A (single1 μ x ((Module.finBasis ℂ
      (GaugeGroup.lieCSubmodule hG) k : GaugeGroup.lieCSubmodule hG) : Mat)) U) •
        (((trEquiv hG).symm ((Module.finBasis ℂ (GaugeGroup.lieCSubmodule hG)).coord k) :
          GaugeGroup.lieCSubmodule hG) : Mat) := by
  set b := Module.finBasis ℂ (GaugeGroup.lieCSubmodule hG)
  set φ : Module.Dual ℂ (GaugeGroup.lieCSubmodule hG) := (a ^ 4)⁻¹ • ((hessBilL a A U).comp
    ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) μ).comp
      ((LinearMap.single ℂ (fun _ : Site n => Mat) x).comp (GaugeGroup.lieCSubmodule hG).subtype)))
  have hφ : φ = ∑ k, φ (b k) • b.coord k := (b.sum_dual_apply_smul_coord φ).symm
  have e : hessOp' a hG U A μ x = (((trEquiv hG).symm φ : GaugeGroup.lieCSubmodule hG) : Mat) := rfl
  rw [e, hφ, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Submodule.coe_smul]
  congr 1

/-- The trace-pairing correction is analytic in the links. -/
lemma hessOp'_analyticAt_of_links [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (a : ℂ)
    {U : P → Config N n} {p₀ : P} (hU : ∀ μ x, AnalyticAt ℂ (fun p => (U p μ x : Mat)) p₀)
    (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => hessOp' a hG (U p) A μ x) p₀ := by
  simp only [hessOp'_basis hG a _ A μ x]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    (analyticAt_const.fun_mul (hessBil_analyticAt_of_links a hU A _)).smul analyticAt_const

lemma hessOp'_cfgX_analyticAt [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (a : ℂ) {X₀ : Fin 4 → Site n → Mat}
    (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun X : Fin 4 → Site n → Mat => hessOp' a hG (cfgX X) A μ x) X₀ :=
  hessOp'_analyticAt_of_links hG a (cfgX_analyticAt X₀) A μ x

/-- The Yang–Mills Hessian is analytic for any analytic family of links. -/
lemma hessOp_analyticAt_of_links [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (a : ℂ)
    {U : P → Config N n} {p₀ : P} (hU : ∀ μ x, AnalyticAt ℂ (fun p => (U p μ x : Mat)) p₀)
    (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => hessOp a hG (U p) A μ x) p₀ := by
  simp only [hessOp, Pi.add_apply]
  refine AnalyticAt.fun_add ?_ (hessOp'_analyticAt_of_links hG a hU A μ x)
  simp only [Ds2]
  refine Finset.analyticAt_fun_sum _ fun ν _ => ?_
  split_ifs
  · exact Dbw_analyticAt_of_links (f := fun p => D1 a (U p) A ν μ) a hU
      (fun z => D1_analyticAt_of_links a hU A ν μ z) ν x
  · exact analyticAt_const

lemma hessOp_cfgX_analyticAt [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (a : ℂ) {X₀ : Fin 4 → Site n → Mat}
    (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun X : Fin 4 → Site n → Mat => hessOp a hG (cfgX X) A μ x) X₀ :=
  hessOp_analyticAt_of_links hG a (cfgX_analyticAt X₀) A μ x

end HessOp

end SFAnalytic
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
open SFAnalytic MultiscaleAverages

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
/-- **`thm:small-field`(ii) for `Δ_𝖺`, on the torus**: at every regular `X₀` with `α₁L` small, `X ↦ Δ_𝖺(e^{iX})A` is
analytic (`hessOp_cfgX_analyticAt` for `Δ(U)`, `PR_analyticAt_torus` for `R` between the covariant derivatives, and
`constraintOp_analyticAt_torus` for `Q^*𝖺Q`). -/
theorem DeltaA_analyticAt_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Mat} {α₁ η δ : ℝ} (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ RMS)
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ RMS)
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
      (A : Fin 4 → Site NF → Mat),
      AnalyticAt ℂ (fun X' => SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1
        Set.univ ha A) X := by
  obtain ⟨cR, hcR, hPR⟩ := PR_analyticAt_torus h₀ hh₀ G hGc hN hG
  obtain ⟨cQ, hcQ, hQ⟩ := constraintOp_analyticAt_torus h₀ hh₀ G hGc hN
  refine ⟨min cR cQ, lt_min hcR hcQ, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc ha A => ?_⟩
  subst hSL
  have hR := (hPR S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc (lt_of_lt_of_le hαc (min_le_left _ _))).2.2
  have hC := hQ S rfl hRM hn H.hX H.hα0 ((lt_of_lt_of_le hαc (min_le_right _ _)).le) (((1 : ℝ) : ℂ)) A
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have hid : ∀ μ z, AnalyticAt ℂ (fun X' : Fin 4 → Site NF → Mat => X' μ z) X := fun μ z =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site NF → Mat) μ)).analyticAt X
  -- `R(e^{iX})` as a continuous linear map, and `R D^* A`
  have hRcl : AnalyticAt ℂ (fun X' => eclm (SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 Set.univ)) X := eclm_analyticAt fun f => pi_analyticAt fun z => hR f z
  have hDs : AnalyticAt ℂ (fun X' => SequenceOperators.Ds1L a (cfgX X') A) X := pi_analyticAt fun x => by
    simp only [SequenceOperators.Ds1L_apply, Ds1]
    exact Finset.analyticAt_fun_sum _ fun μ _ =>
      Dbw_cfgX_analyticAt (g := fun p => p) (f := fun _ => A μ) a hid (fun _ => analyticAt_const) μ x
  have hRD : AnalyticAt ℂ (fun X' => SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 Set.univ (SequenceOperators.Ds1L a (cfgX X') A)) X := clm_apply_analyticAt hRcl hDs
  have hRDz : ∀ z, AnalyticAt ℂ (fun X' => SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 Set.univ (SequenceOperators.Ds1L a (cfgX X') A) z) X := fun z =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).analyticAt _).comp_of_eq hRD rfl
  refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_
  have e : ∀ X' : Fin 4 → Site NF → Mat, SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 Set.univ ha A μ x = hessOp a hG (cfgX X') A μ x +
        Dfw a (cfgX X') μ (SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat))
          (cfgX X') 1 Set.univ (SequenceOperators.Ds1L a (cfgX X') A)) x +
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') ((1 : ℝ) : ℂ) A μ x :=
    fun X' => rfl
  simp only [e]
  refine ((hessOp_cfgX_analyticAt hG a A μ x).add ?_).add
    (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hC μ) x)
  exact Dfw_cfgX_analyticAt (g := fun p => p)
    (f := fun X' => SequenceOperators.Rs S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 Set.univ (SequenceOperators.Ds1L a (cfgX X') A)) a hid hRDz μ x

end SFBounds

end CoreLean

end
