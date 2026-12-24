module

public import CoreLean.GD13

@[expose] public section

/-! # `lem:g-walks`: the families of the global factors

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9966–9984): the products (G4)–(G11) contain the global factors `D_κπG_a`,
`Q'πG_a`, `G_a`, `πG_a` and `D_κπG_aQ'^*`. `lem:sup-walks` gives the families of `a₀D_κG'`, `a₀²Q'G'`, `a₀²G'` and
`a₀D_κG'Q'^*` (`𝒟 = D_κ` forward, `p = 1`, the factor `a₀`; `𝒟 = 1`, `p = 2`, the factor `a₀²`), from sources to sources
after the conversions `src_in` (inputs of `Q'^*`), `famA_src` (outputs of `Q'`). `π` and the scalar `a₀` are composed on
the left (`cpi_family`: the block norm of `cπg` is at most `|c|√N` times that of `g`, and `cπ` commutes with the
adjoint action of `G^c`). The expansions hold at the good configurations at which `D_κπ = πD_κ` (links in `G^c`) and
`Q'π = πQ'` (transports in `G^c`).
* `cpi_blk`, `cpi_act`, `cpi_family`, `GoodG`, `gw_global_families`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Pi

variable {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **`‖cπg‖_{∞,Δ(y)} ≤ |c|√N‖g‖_{∞,Δ(y)}`.** -/
lemma cpi_blk (c : ℂ) (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) (y : Bp S) :
    (sourceKind (N := N) (S := S)).blk U ((c • piL hG S) g) y ≤
      (‖c‖ * Real.sqrt N) * (sourceKind (N := N) (S := S)).blk U g y :=
  supSet_comp_le _ _ _ (by positivity) fun x _ => by
    rw [norm_unit, norm_unit, ContinuousLinearMap.smul_apply, Pi.smul_apply, norm_smul, piL_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (WalkGSeries.norm_piProj_le hG _) (norm_nonneg _)

/-- **`cπ` commutes with the adjoint action of `G^c`.** -/
lemma cpi_act (c : ℂ) (u : Fine → GLN) (hu : ∀ x, u x ∈ G.complexified) (g : Fine → Mat) :
    (c • piL hG S) ((sourceKind (N := N) (S := S)).act u g) =
      (sourceKind (N := N) (S := S)).act u ((c • piL hG S) g) := by
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, pi_act hG u hu]
  funext x
  show c • Ad (u x) (piL hG S g x) = Ad (u x) (c • piL hG S g x)
  simp only [Ad, Matrix.mul_smul, Matrix.smul_mul]

/-- **A family followed by `cπ`.** -/
theorem cpi_family {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] {κ₁ : ObjKind (S := S) E₁}
    {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] (Fine → Mat)}
    (h : IsWalkFamily G κ₁ (sourceKind (N := N) (S := S)) 𝔔 B p δ ω b K) (c : ℂ) :
    IsWalkFamily G κ₁ (sourceKind (N := N) (S := S)) 𝔔 ((‖c‖ * Real.sqrt N) * B) p δ ω
      (fun ι => (‖c‖ * Real.sqrt N) * b ι) (fun ι Φ => (c • piL hG S).comp (K ι Φ)) := by
  exact h.comp_left (c • piL hG S) (by positivity) (cpi_blk hG c) sourceKind_nonneg (cpi_act hG c)

end Pi

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "CL" => (Fine → Mat) →L[ℂ] (Fine → Mat)
local notation "a0c" => (((SequenceAverages.a0 S : ℝ) : ℂ))

/-- **An explicit family with an expansion of `A` at the configurations of `P`**: the walks `ω` and the terms `K` are
given, the numbers `b` asserted. -/
def HasFamE {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (G : GaugeGroup N) (κ₁ : ObjKind (N := N) (S := S) E₁)
    (κ₂ : ObjKind (N := N) (S := S) E₂) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (B : ℝ) (p : ℤ)
    (δ : ℝ) (P : Quad S N → Prop) {I : Type} (ω : I → RWalk hD RW) (K : I → Quad S N → E₁ →L[ℂ] E₂)
    (A : Quad S N → E₁ →L[ℂ] E₂) : Prop :=
  ∃ b : I → ℝ, IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K ∧ ∀ Φ, P Φ → IsWalkExpansion K Φ (A Φ)

section HasFamE

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {G : GaugeGroup N} {κ₁ : ObjKind (N := N) (S := S) E₁}
  {κ₂ : ObjKind (N := N) (S := S) E₂} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {P : Quad S N → Prop}

/-- Equal terms give the same explicit family. -/
lemma HasFamE.congrK {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {K K' : I → Quad S N → E₁ →L[ℂ] E₂}
    {A : Quad S N → E₁ →L[ℂ] E₂} (h : HasFamE G κ₁ κ₂ 𝔔 B p δ P ω K A) (hK : ∀ ι Φ, K ι Φ = K' ι Φ) :
    HasFamE G κ₁ κ₂ 𝔔 B p δ P ω K' A := by
  obtain ⟨b, hf, hx⟩ := h
  refine ⟨b, hf.recast rfl rfl (fun _ => rfl) hK, fun Φ hΦ f => ?_⟩
  have := hx Φ hΦ f
  simp only [hK] at this
  exact this

/-- **The union of two explicit families** is an explicit family of the sum. -/
lemma HasFamE.union {B₁ B₂ : ℝ} {p : ℤ} {δ : ℝ} {I₁ I₂ : Type} {ω₁ : I₁ → RWalk hD RW} {ω₂ : I₂ → RWalk hD RW}
    {K₁ : I₁ → Quad S N → E₁ →L[ℂ] E₂} {K₂ : I₂ → Quad S N → E₁ →L[ℂ] E₂} {A₁ A₂ : Quad S N → E₁ →L[ℂ] E₂}
    (h₁ : HasFamE G κ₁ κ₂ 𝔔 B₁ p δ P ω₁ K₁ A₁) (h₂ : HasFamE G κ₁ κ₂ 𝔔 B₂ p δ P ω₂ K₂ A₂) :
    HasFamE G κ₁ κ₂ 𝔔 (B₁ + B₂) p δ P (Sum.elim ω₁ ω₂) (Sum.elim K₁ K₂) (fun Φ => A₁ Φ + A₂ Φ) := by
  obtain ⟨b₁, hf₁, hx₁⟩ := h₁
  obtain ⟨b₂, hf₂, hx₂⟩ := h₂
  exact ⟨Sum.elim b₁ b₂, hf₁.sum hf₂, fun Φ hΦ => (hx₁ Φ hΦ).sum (hx₂ Φ hΦ)⟩

/-- A family of an equal operator, with an equal constant. -/
lemma HasFamE.congr {B B' : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    {A A' : Quad S N → E₁ →L[ℂ] E₂} (h : HasFamE G κ₁ κ₂ 𝔔 B p δ P ω K A) (hB : B = B')
    (hA : ∀ Φ, P Φ → A Φ = A' Φ) : HasFamE G κ₁ κ₂ 𝔔 B' p δ P ω K A' := by
  obtain ⟨b, hf, hx⟩ := h
  subst hB
  exact ⟨b, hf, fun Φ hΦ => hA Φ hΦ ▸ hx Φ hΦ⟩

/-- An explicit family at a smaller set of configurations. -/
lemma HasFamE.mono_P {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    {A : Quad S N → E₁ →L[ℂ] E₂} {P' : Quad S N → Prop} (h : HasFamE G κ₁ κ₂ 𝔔 B p δ P ω K A)
    (hP : ∀ Φ, P' Φ → P Φ) : HasFamE G κ₁ κ₂ 𝔔 B p δ P' ω K A := by
  obtain ⟨b, hf, hx⟩ := h
  exact ⟨b, hf, fun Φ hΦ => hx Φ (hP Φ hΦ)⟩

end HasFamE

/-- **The terms `a₀D_κG'_ω` and `a₀D_κG'_ωQ'^*`** (`lem:sup-walks` with `𝒟 = D_κ`). -/
abbrev supKD {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (κ : Fin 4) (rQ : Bool) (j : SupIdx hD)
    (Φ : Quad S N) : CL :=
  LinearMap.toContinuousLinearMap (a0c • (diffSel Φ.U (some (false, κ)) * supG hme heM hD j Φ *
    (if rQ then Qsd S Φ.U else 1)))

/-- **The good configurations** of the expansions: admissible, `WalkConfig`, links and transports in `G^c`. -/
def GoodG {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (RW : ℕ) (G : GaugeGroup N) (cw aw : ℝ) (Φ : Quad S N) : Prop :=
  Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U ∧
    (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
    (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified)

omit [NeZero N] in
lemma cpi_toCL {G : GaugeGroup N} (hG : G.LieInput) (c : ℂ) (X : Op) :
    (c • piL hG S).comp (LinearMap.toContinuousLinearMap X) =
      LinearMap.toContinuousLinearMap ((c • piF0 hG Set.univ : Op) * X) := by
  ext f x
  rfl

lemma IsWalkExpansion.congrK {I : Type} {K K' : I → Quad S N → CL}
    {Φ : Quad S N} {A : CL} (h : IsWalkExpansion K Φ A) (hK : ∀ ι, K ι Φ = K' ι Φ) : IsWalkExpansion K' Φ A :=
  fun f => by
    have := h f
    simp only [hK] at this
    exact this

lemma exp_cpi {G : GaugeGroup N} (hG : G.LieInput) {I : Type} {K : I → Quad S N → CL} {Φ : Quad S N} {A A' : CL}
    (c : ℂ) (h : IsWalkExpansion K Φ A) (hA : A' = (c • piL hG S).comp A) :
    IsWalkExpansion (fun ι Φ => (c • piL hG S).comp (K ι Φ)) Φ A' := by
  rw [hA]
  exact h.comp_left _

/-- `D_κπ(c²X)Y = (cπ)(c D_κXY)` at links in `G^c`. -/
lemma opD {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified) (κ : Fin 4) (c : ℂ) (X Y : Op) :
    DdL true U κ * (piF0 hG Set.univ * (c ^ 2 • X)) * Y =
      (c • piF0 hG Set.univ : Op) * (c • (DdL true U κ * X * Y)) := by
  have hc := DdL_pi_comm hG U hU κ
  rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← mul_assoc,
    hc, mul_assoc, mul_assoc, mul_assoc]

/-- **The families of the global factors of (G4)–(G11)**, from `lem:sup-walks`. -/
theorem gw_global_families (G : GaugeGroup N) (hG : G.LieInput) (hsup : SupWalksStatementT G) (R₀ : SeqDom)
    (h28 : 28 ≤ R₀.L) :
    ∃ (m₀ e₀ mw : ℕ) (aw cw Cn Bsf Cw δsf : ℝ), 0 < aw ∧ 0 < cw ∧ 0 < Cn ∧ 0 < Bsf ∧ 0 < Cw ∧ 0 < δsf ∧
    ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
      (heM : e + 1 ≤ S.mM),
      10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Cw ≤ (S.L : ℝ) ^ S.mM →
    ∀ (RW : ℕ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (κ : Fin 4),
      HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (‖(((SequenceAverages.a0 S : ℝ) : ℂ))‖ * Real.sqrt N * (48 * Cn * Bsf)) 1 (δsf / 2) (GoodG hD RW G cw aw)
        (supWalk hD RW) (fun j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ false j Φ))
        (fun Φ => LinearMap.toContinuousLinearMap (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop Φ.U))) ∧
      HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) (Real.sqrt N * (2 * (48 * Cn * Bsf)))
        2 (δsf / 2) (GoodG hD RW G cw aw) (supWalk hD RW) (fun j Φ => ((1 : ℂ) • piL hG S).comp (supKA hme heM hD j Φ))
        (fun Φ => LinearMap.toContinuousLinearMap (Qd S Φ.U * (piF0 hG Set.univ * Gaop Φ.U))) ∧
      HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) (48 * Cn * Bsf) 2 (δsf / 2)
        (GoodG hD RW G cw aw) (supWalk hD RW) (supKG hme heM hD)
        (fun Φ => LinearMap.toContinuousLinearMap (Gaop Φ.U)) ∧
      HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) (Real.sqrt N * (48 * Cn * Bsf)) 2
        (δsf / 2) (GoodG hD RW G cw aw) (supWalk hD RW) (fun j Φ => ((1 : ℂ) • piL hG S).comp (supKG hme heM hD j Φ))
        (fun Φ => LinearMap.toContinuousLinearMap (piF0 hG Set.univ * Gaop Φ.U)) ∧
      HasFamE G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (‖(((SequenceAverages.a0 S : ℝ) : ℂ))‖ * Real.sqrt N * (2 * (48 * Cn * Bsf))) 1 (δsf / 2)
        (GoodG hD RW G cw aw)
        (supWalk hD RW) (fun j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ true j Φ))
        (fun Φ => LinearMap.toContinuousLinearMap (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop Φ.U) * Qsd S Φ.U)) := by
  obtain ⟨m₀, e₀, mw, aw, cw, Cn, Bsf, Cw, δsf, haw, hcw, hCn, hBsf, hCw, hδ, h⟩ := hsup R₀ h28
  refine ⟨m₀, e₀, mw, aw, cw, Cn, Bsf, Cw, δsf, haw, hcw, hCn, hBsf, hCw, hδ, ?_⟩
  intro S hSL hM hR e m' hme heM h1 h2 h3 h4 h5 h6 h7 h8 h9 RW hD κ
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  -- `G_a` and `Q'G_a`
  obtain ⟨ωA, hcA, hAfam, hAexp⟩ := (h S hSL hM hR hme heM h1 h2 h3 h4 h5 h6 h7 h8 h9 RW hD none true false).1
  obtain ⟨ωG, hcG, hGfam, hGexp⟩ := (h S hSL hM hR hme heM h1 h2 h3 h4 h5 h6 h7 h8 h9 RW hD none false false).1
  obtain rfl : ωA = supWalk hD RW := funext fun j => RWalk.ext_cubes (hcA j)
  obtain rfl : ωG = supWalk hD RW := funext fun j => RWalk.ext_cubes (hcG j)
  have hA1 : IsWalkFamily G (sourceKind (N := N) (S := S)) pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
      (2 * (48 * Cn * Bsf)) 2 (δsf / 2) (supWalk hD RW)
      (fun j => 2 * (24 * Cn * Bsf) * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • (Qd S Φ.U *
        WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir S hM hR hD)
          (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD Φ.U q))
          j.1.1 j.1.2))) := by
    convert hAfam using 1
    · rfl
    · rfl
    · norm_num
    · rfl
    · funext j
      norm_num
    · funext j Φ
      simp [diffSel]
  have hAs := famA_src hA1 le_rfl le_rfl
  have hGs := hGfam.congr_params (B' := 48 * Cn * Bsf) (p' := 2) (by norm_num) rfl rfl
  have hAx : ∀ Φ, GoodG hD RW G cw aw Φ → IsWalkExpansion _ Φ (LinearMap.toContinuousLinearMap (Qd S Φ.U * Gaop Φ.U)) :=
    fun Φ hΦ => by
      convert hAexp Φ ⟨hΦ.1, hΦ.2.1⟩ using 2
      simp [Gaop, Gp', diffSel]
  have hGx : ∀ Φ, GoodG hD RW G cw aw Φ → IsWalkExpansion _ Φ (LinearMap.toContinuousLinearMap (Gaop Φ.U)) :=
    fun Φ hΦ => by
      convert hGexp Φ ⟨hΦ.1, hΦ.2.1⟩ using 2
      simp [Gaop, Gp', diffSel]
  -- `a₀D_κG'` and `a₀D_κG'Q'^*`
  obtain ⟨ωD, hcD, hDfam, hDexp⟩ :=
    (h S hSL hM hR hme heM h1 h2 h3 h4 h5 h6 h7 h8 h9 RW hD (some (false, κ)) false false).1
  obtain ⟨ωE, hcE, hEfam, hEexp⟩ :=
    (h S hSL hM hR hme heM h1 h2 h3 h4 h5 h6 h7 h8 h9 RW hD (some (false, κ)) false true).1
  obtain rfl : ωD = supWalk hD RW := funext fun j => RWalk.ext_cubes (hcD j)
  obtain rfl : ωE = supWalk hD RW := funext fun j => RWalk.ext_cubes (hcE j)
  have hDs := hDfam.congr_params (B' := 48 * Cn * Bsf) (p' := 1) (by norm_num) (by simp) rfl
  have hEs := (hEfam.congr_params (B' := 2 * (48 * Cn * Bsf)) (p' := 1) (by norm_num) (by simp) rfl).src_in
  have hU2 : ∀ U : Config N (SequenceAverages.N0 S), Gaop U = (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 •
      cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq U (Wf S U)) := fun U => rfl
  refine ⟨HasFamE.congrK ⟨_, (cpi_family hG hDs (((SequenceAverages.a0 S : ℝ) : ℂ))).congr_params (by ring) rfl rfl,
      fun Φ hΦ => ?_⟩ (fun j Φ => by simp [supKD]),
    ⟨_, (cpi_family hG hAs 1).congr_params (by simp) rfl rfl, fun Φ hΦ => ?_⟩,
    HasFamE.congrK ⟨_, hGs, fun Φ hΦ => (hGx Φ hΦ).congrK fun j => rfl⟩ (fun j Φ => by simp [diffSel]),
    HasFamE.congrK ⟨_, (cpi_family hG hGs 1).congr_params (by simp) rfl rfl, fun Φ hΦ => ?_⟩
      (fun j Φ => by simp [diffSel]),
    HasFamE.congrK ⟨_, (cpi_family hG hEs (((SequenceAverages.a0 S : ℝ) : ℂ))).congr_params (by ring) rfl rfl,
      fun Φ hΦ => ?_⟩ (fun j Φ => by simp [supKD])⟩
  · refine exp_cpi hG _ (hDexp Φ ⟨hΦ.1, hΦ.2.1⟩) ?_
    rw [cpi_toCL]
    refine congrArg LinearMap.toContinuousLinearMap ?_
    show DdL true Φ.U κ * (piF0 hG Set.univ * Gaop Φ.U) = (((((SequenceAverages.a0 S : ℝ) : ℂ))) •
      piF0 hG Set.univ : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) *
        ((((SequenceAverages.a0 S : ℝ) : ℂ)) • (1 * diffSel Φ.U (some (false, κ)) *
        cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) * 1))
    have := opD hG Φ.U hΦ.2.2.1 κ (((SequenceAverages.a0 S : ℝ) : ℂ))
      (cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))) 1
    rw [mul_one, mul_one] at this
    rw [hU2, this, one_mul, mul_one, DdL_eq_diffSel]
  · refine exp_cpi hG _ ((hAx Φ hΦ).congrK fun j => by simp [diffSel]) ?_
    beta_reduce
    rw [cpi_toCL, one_smul, ← mul_assoc, Qd_pi_comm hG S Φ.U hΦ.2.2.2, mul_assoc]
  · refine exp_cpi hG _ ((hGx Φ hΦ).congrK fun j => rfl) ?_
    rw [cpi_toCL, one_smul]
  · refine exp_cpi hG _ (hEexp Φ ⟨hΦ.1, hΦ.2.1⟩) ?_
    rw [cpi_toCL]
    refine congrArg LinearMap.toContinuousLinearMap ?_
    show DdL true Φ.U κ * (piF0 hG Set.univ * Gaop Φ.U) * Qsd S Φ.U = (((((SequenceAverages.a0 S : ℝ) : ℂ))) •
      piF0 hG Set.univ : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) *
        ((((SequenceAverages.a0 S : ℝ) : ℂ)) • (1 * diffSel Φ.U (some (false, κ)) *
        cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) *
          Qsd S Φ.U))
    rw [hU2, opD hG Φ.U hΦ.2.2.1 κ, one_mul, DdL_eq_diffSel]

end WalkFamilies
end CoreLean

end
