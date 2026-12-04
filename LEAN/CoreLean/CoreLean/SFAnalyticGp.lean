/-
`thm:small-field`(ii) for `G'` on the torus: `X ↦ G'(e^{iX})f` is analytic at every regular `X₀` with `α₁L` small
(`Δ'_𝖺 = D^*D + Q'^*𝖺Q'` is analytic in `X` through the links, `Wf_analyticAt_torus`, `Qpseq_eq`, `QpseqStar_eq`;
`cinv_analyticAt` at the unit of `Gp_exists`).
-/
import CoreLean.SFAnalyticOps

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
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
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma Ad_analyticAt {W : E → GLN} {Z : E → Mat} {p₀ : E} (hW : AnalyticAt ℂ (fun p => ((W p : GLN) : Mat)) p₀)
    (hZ : AnalyticAt ℂ Z p₀) : AnalyticAt ℂ (fun p => Ad (W p) (Z p)) p₀ := by
  simp only [Ad]
  exact (hW.fun_mul hZ).fun_mul (inv_analyticAt hW)

lemma pi_analyticAt {ι : Type*} [Fintype ι] {F : E → ι → Mat} {p₀ : E} (h : ∀ i, AnalyticAt ℂ (fun p => F p i) p₀) :
    AnalyticAt ℂ F p₀ := analyticAt_pi_iff.2 h

lemma Dfw_analyticAt_of_links {n : ℕ} [NeZero n] (a : ℂ)
    {f : E → Site n → Mat} {U : E → Config N n} {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => (U p μ z : Mat)) p₀)
    (hf : ∀ z, AnalyticAt ℂ (fun p => f p z) p₀) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => Dfw a (U p) μ (f p) x) p₀ := by
  simp only [Dfw]
  exact ((Ad_analyticAt (hU μ x) (hf _)).sub (hf x)).fun_const_smul (c := a⁻¹)

lemma Dbw_analyticAt_of_links {n : ℕ} [NeZero n] (a : ℂ)
    {f : E → Site n → Mat} {U : E → Config N n} {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => (U p μ z : Mat)) p₀)
    (hf : ∀ z, AnalyticAt ℂ (fun p => f p z) p₀) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => Dbw a (U p) μ (f p) x) p₀ := by
  have hv (p : E) : (U p).val ⟨x, μ, false⟩ = (U p μ (x - unit n μ))⁻¹ := rfl
  simp only [Dbw, hv]
  exact ((Ad_analyticAt (inv_analyticAt (hU μ _)) (hf _)).sub (hf x)).fun_const_smul (c := a⁻¹)

lemma Dfw_cfgX_analyticAt {n : ℕ} [NeZero n] (a : ℂ) {f : E → Site n → Mat} {g : E → Fin 4 → Site n → Mat}
    {p₀ : E} (hg : ∀ μ z, AnalyticAt ℂ (fun p => g p μ z) p₀) (hf : ∀ z, AnalyticAt ℂ (fun p => f p z) p₀)
    (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun p => Dfw a (cfgX (g p)) μ (f p) x) p₀ := by
  refine Dfw_analyticAt_of_links a (U := fun p => cfgX (g p)) (fun μ z => ?_) hf μ x
  simp only [cfgX, expU_val]
  exact (NormedSpace.exp_analytic _).comp_of_eq ((hg μ z).fun_const_smul (c := Complex.I)) rfl

lemma Dbw_cfgX_analyticAt {n : ℕ} [NeZero n] (a : ℂ) {f : E → Site n → Mat} {g : E → Fin 4 → Site n → Mat}
    {p₀ : E} (hg : ∀ μ z, AnalyticAt ℂ (fun p => g p μ z) p₀) (hf : ∀ z, AnalyticAt ℂ (fun p => f p z) p₀)
    (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun p => Dbw a (cfgX (g p)) μ (f p) x) p₀ := by
  refine Dbw_analyticAt_of_links a (U := fun p => cfgX (g p)) (fun μ z => ?_) hf μ x
  simp only [cfgX, expU_val]
  exact (NormedSpace.exp_analytic _).comp_of_eq ((hg μ z).fun_const_smul (c := Complex.I)) rfl

/-- The scalar average of an analytic family depends analytically on its transports. -/
lemma Qpseq_analyticAt_of_transports [NeZero N] {U : E → Config N NF} {p₀ : E}
    (hWa : ∀ y ∈ detB S.toDomSeq, ∀ x, AnalyticAt ℂ (fun p => (Wf S (U p) y x : Mat)) p₀)
    {f : E → Site NF → Mat} (hf : ∀ x, AnalyticAt ℂ (fun p => f p x) p₀)
    (b : SequenceIndex.BPt S) :
    AnalyticAt ℂ (fun p => SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U p) (f p) b) p₀ := by
  simp only [Qpseq_eq, avgW]
  obtain ⟨hb, -⟩ := ptOfBP_spec S b
  refine AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun o _ => ?_)
  exact Ad_analyticAt (hWa _ hb _) (hf _)

/-- `Q'(e^{iX})f` at a point of `𝐁` is analytic in `X` where the transports are. -/
lemma Qpseq_analyticAt [NeZero N] {X : Fin 4 → Site NF → Mat}
    (hWa : ∀ y ∈ detB S.toDomSeq, ∀ x, AnalyticAt ℂ (fun X' => ((Wf S (cfgX X') y x : GLN) : Mat)) X)
    (f : Site NF → Mat) (b : SequenceIndex.BPt S) :
    AnalyticAt ℂ (fun X' => SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') f b) X :=
  Qpseq_analyticAt_of_transports S (f := fun _ => f) hWa (fun _ => analyticAt_const) b

/-- The transpose of the scalar average depends analytically on its transports. -/
lemma QpseqStar_analyticAt_of_transports [NeZero N] {U : E → Config N NF} {p₀ : E}
    (hWa : ∀ y ∈ detB S.toDomSeq, ∀ x, AnalyticAt ℂ (fun p => (Wf S (U p) y x : Mat)) p₀)
    {μ : E → SequenceIndex.BPt S → Mat} (hμ : ∀ b, AnalyticAt ℂ (fun p => μ p b) p₀)
    (x : Site NF) :
    AnalyticAt ℂ (fun p => SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (U p)
      (μ p) x) p₀ := by
  have e (p : E) : SequenceOperators.QpseqStar S (fun _ => True)
      (fun W => LogM (W : Mat)) (U p) (μ p) x =
      Ad (Wf S (U p) (bc S.toDomSeq x) x)⁻¹ (extB S (μ p) (bc S.toDomSeq x)) := by
    rw [QpseqStar_eq S (U p) (μ p)]; rfl
  simp only [e, extB]
  refine Ad_analyticAt (inv_analyticAt (hWa _ (bc_mem_detB S x) x)) ?_
  split_ifs with h
  · exact hμ _
  · exact analyticAt_const

/-- `Q'^*(e^{iX})μ(X)` is analytic in `X` for an analytic family `μ`. -/
lemma QpseqStar_analyticAt [NeZero N] {X : Fin 4 → Site NF → Mat}
    (hWa : ∀ y ∈ detB S.toDomSeq, ∀ x, AnalyticAt ℂ (fun X' => ((Wf S (cfgX X') y x : GLN) : Mat)) X)
    {μ : (Fin 4 → Site NF → Mat) → SequenceIndex.BPt S → Mat} (hμ : ∀ b, AnalyticAt ℂ (fun X' => μ X' b) X)
    (x : Site NF) :
    AnalyticAt ℂ (fun X' => SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X')
      (μ X') x) X :=
  QpseqStar_analyticAt_of_transports S hWa hμ x

/-- The retained scalar inverse is analytic where the links and scalar
transports are analytic and the compressed kernel is a unit. -/
theorem Gp_analyticAt_of_transports [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set (Site NF)) {U : E → Config N NF} {p₀ : E}
    (hU : ∀ μ x, AnalyticAt ℂ (fun p => (U p μ x : Mat)) p₀)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x, AnalyticAt ℂ (fun p => (Wf S (U p) y x : Mat)) p₀)
    (hK : IsUnit (ckern (SequenceOperators.piF0 hG D)
      (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (U p₀) 1))) :
    ∀ f : Site NF → Mat, AnalyticAt ℂ (fun p =>
      SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1 D f) p₀ := by
  let a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  let Q (p : E) := SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U p)
  let w (b : SequenceIndex.BPt S) :=
    ((SequenceOperators.aseq 1 S.L b.1.1 : ℝ) : ℂ) * (((b.ay : ℝ) : ℂ) ^ 2)⁻¹
  refine cinv_analyticAt (SequenceOperators.piF0 hG D)
    (T := fun p : E => SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) (U p) 1)
    (p₀ := p₀) ?_ hK
  intro f
  refine pi_analyticAt fun x => AnalyticAt.add ?_ ?_
  · change AnalyticAt ℂ (fun p => ∑ μ : Fin 4, Dbw a (U p) μ (Dfw a (U p) μ f) x) p₀
    exact Finset.analyticAt_fun_sum _ fun μ _ =>
      Dbw_analyticAt_of_links a hU
        (fun z => Dfw_analyticAt_of_links (f := fun _ => f) a hU (fun _ => analyticAt_const) μ z) μ x
  · exact QpseqStar_analyticAt_of_transports S hW (μ := fun p => mulW w (Q p f))
      (fun b => (Qpseq_analyticAt_of_transports S (f := fun _ => f) hW (fun _ => analyticAt_const) b).fun_const_smul)
      x

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(ii) for `G'`, on the torus**: `X ↦ G'(e^{iX})f` is analytic at every regular `X₀` with `α₁L`
small (`Δ'_𝖺` analytic through the links and the transports, `cinv_analyticAt` at the unit of `Gp_exists`). -/
theorem Gp_analyticAt_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Mat} {α₁ η δ : ℝ} (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (f : Site NF → Mat),
      AnalyticAt ℂ (fun X' => SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1
        Set.univ f) X := by
  obtain ⟨cW, hcW, hWan⟩ := Wf_analyticAt_torus h₀ hh₀ G hGc hN
  obtain ⟨cG, hcG, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min cW cG, lt_min hcW hcG, fun S hSL hRM hn hGG X α₁ η δ H hXc hαc f => ?_⟩
  subst hSL
  have hWa := hWan S rfl hRM hn H.hX H.hα0 ((lt_of_lt_of_le hαc (min_le_left _ _)).le)
  have hWc := hWG S rfl hRM hn hGG H.hX H.hα0 hXc (lt_of_lt_of_le hαc (min_le_right _ _))
  have hUc := cfgX_mem_Gc S hXc
  have hcomm := DeltaS_comm_pi S hG (cfgX X) (Wf S (cfgX X)) (fun μ x Z => proj_Ad hG (hUc μ x) Z)
    (fun y hy x hx Z => proj_Ad hG (hWc y hy x hx) Z)
  have hUG := Gp_exists S hG (cfgX X) hcomm (H.hK (N := N))
  exact Gp_analyticAt_of_transports S hG Set.univ (cfgX_analyticAt X) hWa hUG f

set_option maxHeartbeats 6400000 in
/-- **`thm:small-field`(ii) for `(Q'G'²Q'^*)^{-1}`, `P`, and `R`, on the torus**: at every regular `X₀` with `α₁L` small,
`X ↦ (Q'G'²Q'^*)^{-1}(e^{iX})μ`, `X ↦ P(e^{iX})f`, and `X ↦ R(e^{iX})f` are analytic (`Gp_analyticAt_torus`, the
analyticity of `Q'`, `Q'^*` through the transports, `cinv_analyticAt` at the unit of `blockInv_isUnit`). -/
theorem PR_analyticAt_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Mat} {α₁ η δ : ℝ} (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ RMS)
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ RMS)
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c),
      (∀ (μ : SequenceIndex.BPt S → Mat) b, AnalyticAt ℂ (fun X' => cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S))
        (Mop (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1 Set.univ)
          (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))
          (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))) μ b) X) ∧
      (∀ (f : Site NF → Mat) z, AnalyticAt ℂ (fun X' => SequenceOperators.Ps S hG (fun _ => True)
        (fun W => LogM (W : Mat)) (cfgX X') 1 Set.univ f z) X) ∧
      (∀ (f : Site NF → Mat) z, AnalyticAt ℂ (fun X' => SequenceOperators.Rs S hG (fun _ => True)
        (fun W => LogM (W : Mat)) (cfgX X') 1 Set.univ f z) X) := by
  obtain ⟨cW, hcW, hWan⟩ := Wf_analyticAt_torus h₀ hh₀ G hGc hN
  obtain ⟨cG, hcG, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  obtain ⟨cP, hcP, hGpa⟩ := Gp_analyticAt_torus h₀ hh₀ G hGc hN hG
  refine ⟨min cW (min cG cP), lt_min hcW (lt_min hcG hcP), fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc => ?_⟩
  subst hSL
  have hWa := hWan S rfl hRM hn H.hX H.hα0 ((lt_of_lt_of_le hαc (min_le_left _ _)).le)
  have hWc := hWG S rfl hRM hn hGG H.hX H.hα0 hXc (lt_of_lt_of_le hαc ((min_le_right _ _).trans (min_le_left _ _)))
  have hGp := hGpa S rfl hRM hn hGG H hXc (lt_of_lt_of_le hαc ((min_le_right _ _).trans (min_le_right _ _)))
  have hUc := cfgX_mem_Gc S hXc
  have hU' : ∀ μ x Z, piProj hG (Ad (cfgX X μ x) Z) = Ad (cfgX X μ x) (piProj hG Z) := fun μ x Z =>
    proj_Ad hG (hUc μ x) Z
  have hW' : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  have hT := (H.block_inverse hRMb hRMs4 hsmallT).1
  have hM := Mc_isUnit S X (Wf S (cfgX X)) hT
  have hKM := blockInv_isUnit S hG X hU' hW' hK hT hM
  -- `G'` applied to an analytic family
  have hGcl : AnalyticAt ℂ (fun X' => eclm (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat))
      (cfgX X') 1 Set.univ)) X := eclm_analyticAt hGp
  have hGapp : ∀ {v : (Fin 4 → Site NF → Mat) → Site NF → Mat}, AnalyticAt ℂ v X →
      AnalyticAt ℂ (fun X' => SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat))
        (cfgX X') 1 Set.univ (v X')) X := fun hv => clm_apply_analyticAt hGcl hv
  -- `Q'` applied to an analytic family
  have hQapp : ∀ {v : (Fin 4 → Site NF → Mat) → Site NF → Mat}, AnalyticAt ℂ v X → ∀ b,
      AnalyticAt ℂ (fun X' => SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') (v X') b)
        X := fun {v} hv b => by
    have hvz : ∀ z, AnalyticAt ℂ (fun X' => v X' z) X := fun z =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).analyticAt _).comp_of_eq hv rfl
    have e : ∀ X' : Fin 4 → Site NF → Mat, SequenceOperators.Qpseq S (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X') (v X') b =
        avgW S.toDomSeq (Wf S (cfgX X')) (ptOfBP S b) (v X') := fun X' => Qpseq_eq S (cfgX X') (v X') b
    simp only [e, avgW]
    obtain ⟨hb, -⟩ := ptOfBP_spec S b
    exact AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun o _ => Ad_analyticAt (hWa _ hb _) (hvz _))
  -- `Q'^*` applied to an analytic family
  have hQsapp : ∀ {μ : (Fin 4 → Site NF → Mat) → SequenceIndex.BPt S → Mat}, AnalyticAt ℂ μ X →
      AnalyticAt ℂ (fun X' => SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X')
        (μ X')) X := fun {μ} hμ =>
    pi_analyticAt fun x => QpseqStar_analyticAt S hWa (fun b =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceIndex.BPt S => Mat) b).analyticAt _).comp_of_eq hμ rfl) x
  -- the block operator and its inverse
  have hMop : ∀ μ : SequenceIndex.BPt S → Mat, AnalyticAt ℂ (fun X' => Mop
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1 Set.univ)
      (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))
      (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X')) μ) X := fun μ =>
    pi_analyticAt fun b => hQapp (hGapp (hGapp (hQsapp analyticAt_const))) b
  have hBinv := cinv_analyticAt (SequenceOperators.piFun hG (SequenceIndex.BPt S)) hMop hKM
  have hBinv' : ∀ {μ : (Fin 4 → Site NF → Mat) → SequenceIndex.BPt S → Mat}, AnalyticAt ℂ μ X →
      AnalyticAt ℂ (fun X' => cinv (SequenceOperators.piFun hG (SequenceIndex.BPt S)) (Mop
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') 1 Set.univ)
        (SequenceOperators.Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))
        (SequenceOperators.QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X'))) (μ X')) X :=
    fun hμ => clm_apply_analyticAt (eclm_analyticAt hBinv) hμ
  have hP : ∀ f : Site NF → Mat, AnalyticAt ℂ (fun X' => SequenceOperators.Ps S hG (fun _ => True)
      (fun W => LogM (W : Mat)) (cfgX X') 1 Set.univ f) X := fun f =>
    hGapp (hQsapp (hBinv' (pi_analyticAt fun b => hQapp (hGp f) b)))
  refine ⟨fun μ b => ?_, fun f z => ?_, fun f z => ?_⟩
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceIndex.BPt S => Mat) b).analyticAt _).comp_of_eq
      (hBinv μ) rfl
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).analyticAt _).comp_of_eq (hP f) rfl
  · show AnalyticAt ℂ (fun X' => SequenceOperators.piF0 hG Set.univ f z - SequenceOperators.Ps S hG (fun _ => True)
      (fun W => LogM (W : Mat)) (cfgX X') 1 Set.univ f z) X
    exact analyticAt_const.sub
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site NF => Mat) z).analyticAt _).comp_of_eq (hP f) rfl)

end SFBounds
end CoreLean

end
