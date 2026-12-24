module

public import CoreLean.VW4g3

@[expose] public section

/-! # `lem:vertex-walks`: the inputs of the final assembly

The pieces of `vertex_walks_T` which do not depend on the families: `𝔔^γ_v(c) ⊆ 𝔔_w(c')` for `c ≤ c'`
(`QvT_sub_Qw`) and the admissibility on a larger family (`admissible_sub`); the frames of the small configurations on
`□̃⁹` from `frame_walk_data` (`vw_frame`); the operator of `lem:scalar-walk-expansion`(ii),
`a₀⁻¹(a₀²G')D^*_{1,μ} = a₀G'D^*_{1,μ}` (`vw_T3_eq`, `vw_T3_exp`); the constants of `vw_perS` as functions of `L` and
`m_M` (`vwKyL`, `vwKCL`, `vwBxL`, with `vwKy_eqL`, `vwKC_eqL`, `vwBx_eqL`).
* `QvT_sub_Qw`, `admissible_sub`, `vw_frame`, `vw_T3_eq`, `vw_T3_exp`, `commKL`, `mtKL`, `cpuLL`, `CRL`, `C0LL`,
  `C0AL`, `CmuAL`, `vwKyL`, `vwKCL`, `vwBxL` and their equations. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds PairConcrete
open SmallFieldDecay CompressedInverse SmallFieldBlocks SequenceSymmetry BlockFormDirichlet

/-! ### The constants as functions of `L` and `m_M` -/

/-- `commK` as a function of `L`, `m_M`. -/
def commKL (L m : ℕ) : ℝ :=
  2 * (L : ℝ) ^ 2 + 2 * (258 * 2 ^ 8 * (L : ℝ) ^ 3 + 2 ^ 12 +
    8 * (6 * Cpu L * (L : ℝ) ^ 5 / (L : ℝ) ^ m) * (L : ℝ) ^ 2)

/-- `mtK` as a function of `L`, `m_M`. -/
def mtKL (L m : ℕ) : ℝ :=
  33 * ((L : ℝ) ^ 3 * ((L : ℝ) ^ 2 + 2 * (1 + 2 * Cpu L * (L : ℝ) ^ 4 / (L : ℝ) ^ m)) +
    4 * (L : ℝ) ^ 2 * (1 + 2 * Cpu L * (L : ℝ) ^ 4 / (L : ℝ) ^ m))

/-- `cpuL` as a function of `L`, `m_M`. -/
def cpuLL (L m : ℕ) : ℝ := 2 * Cpu L * (L : ℝ) ^ 4 / (L : ℝ) ^ m

/-- `CR` as a function of `L`. -/
def CRL (L : ℕ) : ℝ := 1 + 4 * (6 * Cpu L * L + (2 * Cpu L ^ 2 + 2 * Csec * (L : ℝ) ^ 2) * (L : ℝ) ^ 2)

/-- `C0L` as a function of `L`, `m_M`. -/
def C0LL (L m : ℕ) : ℝ :=
  200 * (2 * (L : ℝ) ^ 3 * (1 + cpuLL L m) + 2 * (L : ℝ) ^ 2 * CRL L + 2 * (L : ℝ) ^ 6)

/-- `C0A` as a function of `L`, `m_M`. -/
def C0AL (L m : ℕ) : ℝ := 200 * ((L : ℝ) ^ 5 + 4 * (L : ℝ) ^ 2 * (1 + cpuLL L m))

/-- `CmuA` as a function of `L`. -/
def CmuAL (L : ℕ) : ℝ := 200 * ((L : ℝ) ^ 5 + 2 * (L : ℝ) ^ 4)

/-- `vwKy` as a function of `L`, `m_M`. -/
def vwKyL (L m N : ℕ) (δ : ℝ) : ℝ :=
  max (Real.exp (δ * (4 * L * (2 + (L : ℝ) ^ 2))) * (2 * commKL L m * (L : ℝ) ^ 2 + mtKL L m))
    (max (Real.exp (δ * (4 * L * (1 + (L : ℝ) ^ 2))) *
        (Real.sqrt N * (‖-(I / 2)‖ * commKL L m * (L : ℝ) ^ 2)))
      (max (Real.sqrt N * (Real.exp (δ * (4 * L * (3 + (L : ℝ) ^ 2))) * C0LL L m))
        (max (Real.sqrt N * (Real.exp (δ * (4 * L * (3 + (L : ℝ) ^ 2))) * C0AL L m))
          (Real.sqrt N * (Real.exp (δ * (4 * L * (3 + (L : ℝ) ^ 2))) * CmuAL L)))))

/-- `vwKC` as a function of `L`, `m_M`. -/
def vwKCL (L m : ℕ) (δ : ℝ) : ℝ :=
  Real.exp (δ * (4 * L * (1 + (L : ℝ) ^ 2))) *
    ((2 + 8 * (6 * Cpu L * (L : ℝ) ^ 5 / (L : ℝ) ^ m)) * ((L : ℝ) ^ 2 + 2 ^ 12))

/-- `vwBx` with the constant of `𝒞_□` as a function of `L`, `m_M`. -/
def vwBxL (T : SeqDom) (m RW N : ℕ) (δ BD BP BG Bt : ℝ) : ℝ :=
  max (vwCL T RW N δ BD BP BG) (max (vwKCL T.L m (δ / 8)) (max 1 (max Bt BP)))

lemma vwKy_eqL (S : SeqDom) (N : ℕ) (δ : ℝ) : vwKy S N δ = vwKyL S.L S.mM N δ := rfl

lemma vwKC_eqL (S : SeqDom) (δ : ℝ) : vwKC S δ = vwKCL S.L S.mM δ := rfl

lemma vwBx_eqL {S T : SeqDom} (h : S.L = T.L) (RW N : ℕ) (δ BD BP BG Bt : ℝ) :
    vwBx S RW N δ BD BP BG Bt = vwBxL T S.mM RW N δ BD BP BG Bt := by
  unfold vwBx vwBxL
  rw [vwCL_congr h, vwKC_eqL, h]

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

omit [NeZero N] in
/-- **`𝔔^γ_v(c) ⊆ 𝔔_w(c')`** for `c ≤ c'`. -/
lemma QvT_sub_Qw (G : GaugeGroup N) {c c' : ℝ} (h : c ≤ c') (γ β : ℝ) (q : Cube S hM hR) (r : ℕ) :
    QvT (hM := hM) (hR := hR) (N := N) G c γ β q r ⊆ Qw (hM := hM) (hR := hR) (N := N) G c' q r :=
  fun _ hΦ => Qw_mono G h q r (QvT_sub_Qu c γ β q r hΦ)

/-- Admissibility for a family of domains is admissibility for a larger one. -/
lemma admissible_sub {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}
    {𝔔 𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h : ∀ q r, 𝔔 q r ⊆ 𝔔' q r)
    {X : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 X Φ) :
    Admissible hD RW 𝔔' X Φ :=
  fun q r hq hr hX => h q r (hΦ q r hq hr hX)

omit [NeZero N] in
/-- `a₀⁻¹(a₀²G')D^*_{1,μ} = a₀G'D^*_{1,μ}`. -/
lemma vw_T3_eq (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4) (X : Module.End ℂ F0) :
    ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • X) * DbwL S U μ) =
      aC S • X * DbwL S U μ := by
  rw [smul_smul]
  congr 2
  have ha : (((SequenceAverages.a0 S : ℝ) : ℂ)) ≠ 0 := aC_ne S
  field_simp

omit [NeZero N] in
lemma vw_T3_exp {I : Type*} {K : I → Quad S N → F0 →L[ℂ] (Form2 N (SequenceAverages.N0 S) ×
    Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))} {Φ : Quad S N} (μ : Fin 4)
    (h : IsWalkExpansion K Φ (embC (LinearMap.toContinuousLinearMap
      ((((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 •
        Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD) * DbwL S Φ.U μ)))) :
    IsWalkExpansion K Φ
      (embC (LinearMap.toContinuousLinearMap (aC S • Gp' S.toDomSeq Φ.U (Wf S Φ.U) DD * DbwL S Φ.U μ))) := by
  rwa [vw_T3_eq] at h

omit [NeZero N] in
/-- **The frames of the small configurations on `□̃⁹`** from `frame_walk_data`. -/
lemma vw_frame {G : GaugeGroup N} (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    {e m' : ℕ} {hme : m' + 1 ≤ e} {heM : e + 1 ≤ S.mM} {a c : ℝ}
    (h1 : 864 * (S.L : ℝ) ^ 6 * c ≤ 1) (h2 : 486 * (S.L : ℝ) ^ 6 * c ≤ a)
    (hF : ∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ →
        864 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ 1 → 486 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ a →
        smallCfg G q.1 (enl q 9) U α α₁ →
        ∃ V : Config N (SequenceAverages.N0 S),
          (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
            x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = U μ x) ∧
          RetainedScalarWalkData S hM hR hme heM hD V (18 * (S.L : ℝ) ^ 2 * (0 + 27 * (S.L : ℝ) ^ 4 * (α + α₁))) ∧
          ∀ y : Bp S, VectorBlockTransports S V y 2) :
    vwFrameHyp hD G c := by
  intro q Φ hq hΦ
  obtain ⟨α, α₁, hα, hα₁, hlt, hsm⟩ := hΦ
  have hL6 : (0 : ℝ) ≤ (S.L : ℝ) ^ 6 := by positivity
  have k1 : 864 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ 864 * (S.L : ℝ) ^ 6 * c :=
    mul_le_mul_of_nonneg_left hlt.le (by positivity)
  have k2 : 486 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ 486 * (S.L : ℝ) ^ 6 * c :=
    mul_le_mul_of_nonneg_left hlt.le (by positivity)
  obtain ⟨V, hV, -, hT⟩ := hF q (inD_of_inDdir S hM hR hD hq) Φ.U hα hα₁ (k1.trans h1) (k2.trans h2) hsm
  exact ⟨V, hV, hT⟩

section VertexStatement

variable {G : GaugeGroup N} {e m' : ℕ}

/-- **The reversed walks of the transposed terms** `q_n, …, q₁, q` (`lem:transposed-walks`(ii), (iv)). -/
abbrev supWalkRev (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) :
    SupIdx hD → RWalk hD RW :=
  fun j => scalarWalkRev hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2

/-- The terms `D^*_𝐔h²_□` of `lem:local-units`(ii). -/
abbrev vwTD (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) :
    {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → Quad S N →
      Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  fun q Φ => LinearMap.toContinuousLinearMap (Ds1L (PairConcrete.aC S) Φ.U ∘ₗ HL (fun x => hWDir S hM hR hD q.1 x ^ 2))

/-- The terms `a₀²G'_ω` of `lem:transposed-walks`(i). -/
abbrev vwTG (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) :
    SupIdx hD → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  fun j Φ => LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 •
    WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (SFBounds.Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
      (fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD Φ.U q))
      j.1.1 j.1.2)

/-- The transposed walk terms `G'^T_ω` of `lem:transposed-walks`(ii), (iv). -/
abbrev vwTWT (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) :
    SupIdx hD → Config N (SequenceAverages.N0 S) →
      Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  fun j U => scalarDirichletWalkTLinear hM hR hme heM hD U j.1.1 j.1.2

/-- The walks of the family of `P` (`ProjectionWalksStatementT`). -/
abbrev vwTPW (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) :=
  pwPW (supWalk hD RW) (sbiWT hD RW hRW)

/-- The terms of the family of `P` (`ProjectionWalksStatementT`). -/
abbrev vwTPK (hG : G.LieInput) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) :=
  pwPK hG (ωG := supWalk hD RW) (ωC := sbiWT hD RW hRW) (supKG hme heM hD) (sbiKT hG hme heM hD RW hRW)

/-- **The indices of the family of `RD^*_𝐔`** (`lem:vertex-walks`(i)) at `Ω_D = 𝕋`. -/
abbrev vwTRI (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) : Type :=
  vwRI (walkZ hD RW) (vwTPW hD RW hRW) (walkZ hD RW)

/-- **The walks of the family of `RD^*_𝐔`.** -/
abbrev vwTRW (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) :=
  vwRW (walkZ hD RW) (vwTPW hD RW hRW) (walkZ hD RW)

/-- **The terms of the family of `RD^*_𝐔`.** -/
abbrev vwTRK (hG : G.LieInput) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) :=
  vwRK hG (ωD := walkZ hD RW) (ωP := vwTPW hD RW hRW) (ωS := walkZ hD RW) (vwTD hD) (vwTPK hG hme heM hD RW hRW)
    (vwSq hD)

/-- **The indices of the family of `λ`** (`lem:vertex-walks`(i)) at `Ω_D = 𝕋`. -/
abbrev vwTLI (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) : Type :=
  vwLI (walkZ hD RW) (vwTPW hD RW hRW) (walkZ hD RW) (supWalk hD RW)

/-- **The walks of the family of `λ`.** -/
abbrev vwTLW (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) :=
  vwLW (walkZ hD RW) (vwTPW hD RW hRW) (walkZ hD RW) (supWalk hD RW)

/-- **The terms of the family of `λ`.** -/
abbrev vwTLK (hG : G.LieInput) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) :=
  vwLK hG (ωD := walkZ hD RW) (ωP := vwTPW hD RW hRW) (ωS := walkZ hD RW) (ωG := supWalk hD RW) (vwTD hD)
    (vwTPK hG hme heM hD RW hRW) (vwSq hD) (vwTG hme heM hD)

/-- **The indices of the family of `A ↦ 𝔰_A`** (`lem:vertex-walks`(ii)) at `Ω_D = 𝕋`. -/
abbrev vwTIII (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) : Type :=
  vwgI (vwTLW hD RW hRW) (walkZ hD RW) (supWalkRev hD RW) (vwTPW hD RW hRW)

/-- **The walks of the family of `A ↦ 𝔰_A`.** -/
abbrev vwTIIW (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) :=
  vwgW (vwTLW hD RW hRW) (walkZ hD RW) (supWalkRev hD RW) (vwTPW hD RW hRW)

/-- **The terms of the family of `A ↦ 𝔰_A`.** -/
abbrev vwTIIK (hG : G.LieInput) (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (RW : ℕ) (hRW : 2 ≤ RW) :=
  vwPK hG hD (ωD := walkZ hD RW) (ωP := vwTPW hD RW hRW) (ωQ := walkZ hD RW) (ωG := supWalk hD RW)
    (ωT := supWalkRev hD RW) (vwTD hD) (vwTPK hG hme heM hD RW hRW) (vwTG hme heM hD) (vwTWT hme heM hD)

end VertexStatement

open SmallFieldDecay CompressedInverse ConcretePairing in
open Classical in
/-- **`lem:vertex-walks`** (core l. 10172) at `Ω_D = 𝕋`. -/
def VertexWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (aw ccube δ₀ : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < δ₀ ∧
  ∀ mM : ℕ, ∃ Cvx : ℝ, 0 ≤ Cvx ∧ ∀ γ : ℝ, 0 < γ →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔 := QvT (hM := hM) (hR := hR) (N := N) G ccube γ β
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S Set.univ aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let RDs := fun Φ : Quad S N => LinearMap.toContinuousLinearMap
    (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1 D ∘ₗ Ds1L (aC S) Φ.U)
  let lam := fun Φ : Quad S N => LinearMap.toContinuousLinearMap (lamD hG D Φ)
  IsLocalDomains G 𝔔 ∧
  -- (i)
  (∃ b : vwTRI hD RW hRW → ℝ,
    IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 Cvx 0 (δ₀ / 2 ^ 8) (vwTRW hD RW hRW) b
      (vwTRK hG hme heM hD RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (vwTRK hG hme heM hD RW hRW) Φ (RDs Φ)) ∧
  (∃ b : vwTLI hD RW hRW → ℝ,
    IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 Cvx 1 (δ₀ / 2 ^ 9) (vwTLW hD RW hRW) b
      (vwTLK hG hme heM hD RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (vwTLK hG hme heM hD RW hRW) Φ (lam Φ)) ∧
  -- (ii)
  ∃ b : vwTIII hD RW hRW → ℝ,
    let sA := fun (Φ : Quad S N) (A : F1) =>
      ((fun μ ν x => Complex.I • (Φ.K μ ν x * lam Φ A x - lam Φ A x * Φ.K μ ν x) :
          Form2 N (SequenceAverages.N0 S)),
        (vwPsi hG hD Φ A : Form0 N (SequenceAverages.N0 S)), (1 / 2 : ℂ) • vwMt hG hD Φ A)
    IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (Cvx * γ) (-1) (δ₀ / 2 ^ 15) (vwTIIW hD RW hRW) b
      (vwTIIK hG hme heM hD RW hRW) ∧
    (∀ Φ, good Φ → ∀ A, HasSum (fun ι => (vwTIIK hG hme heM hD RW hRW) ι Φ A) (sA Φ A)) ∧
    (∀ Φ, good Φ → ∀ A, fSource Φ.U (sA Φ A) = deltaPiD hG D Φ A) ∧
    ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → Φ.J = Φ'.J → (∀ μ x, Φ.U μ x ∈ G.complexified) →
      (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) →
      (∀ μ ν x, Φ'.K ν μ x = -Φ'.K μ ν x) → Admissible hD RW 𝔔 ((vwTIIW hD RW hRW) ι).X Φ →
      Admissible hD RW 𝔔 ((vwTIIW hD RW hRW) ι).X Φ' → ∀ A, fSource Φ.U ((vwTIIK hG hme heM hD RW hRW) ι Φ A) = fSource Φ.U ((vwTIIK hG hme heM hD RW hRW) ι Φ' A)

end WalkFamilies
end CoreLean

end
