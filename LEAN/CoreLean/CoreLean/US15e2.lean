import CoreLean.US15e4

/-! # `lem:unit-second-entry`, US15e2: the statement on one walk sequence

BALABAN_CORE.tex, `lem:unit-second-entry`, on one walk sequence `T` of the torus: with the outputs of `use_mw_X` (the
family of `Δ^{(2)}` on sources, `G₁` of the Dirichlet problem, the families of `Q`, `Q^*`, `G` and of
`(Y + Σ𝒵)^{-1}`), the families of `GΔ'_π`, `D_𝐔h²_□`, `λ`, the scalar walks (ii), `P`, `𝒞_□`, `𝔰 ↦ Gf_𝔰` on `𝔔_X`, the
unit-map inputs and the one-cube families of `𝒞^T_□`, `𝒞^U_□` on `𝔔_{ΓX}`, and the family of `(x + Γ_S(𝐔, 0))^{-1}`,
the body of `UnitSecondEntryStatementT` (`USEBody`) holds on the sequence under the numerical conditions `USENum`
(`use_i_X`, `use_ii_X`).
* `useBD2_nonneg`, `useBO_nonneg`, `USEBody`, `USENum`, `use_perS_T`. -/

open scoped Matrix.Norms.L2Operator


noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks

open scoped Classical
open PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "E3" => (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
  Form1 N (SequenceAverages.N0 T))

open SmallFieldDecay

omit [NeZero N] in
/-- The constant of the family of `Δ^{(2)}` on sources is nonnegative. -/
lemma useBD2_nonneg (W : SeqDom) (N RW : ℕ) {δ₀ θΓ Cinv Clf Cπ KC2 γ : ℝ} (hCinv : 0 ≤ Cinv) (hClf : 0 ≤ Clf)
    (hCπ : 0 ≤ Cπ) (hKC2 : 0 ≤ KC2) (hγ : 0 ≤ γ) :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let N2 := countN2 W.L RW
    let CXinv₀ := Cinv * (1 + (W.toContSeq).c1 (1 / 4) (δD / 4))
    let CT₀ := (W.toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * (W.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * (W.L : ℝ) ^ 3 *
      N2 ^ 2 * CXinv₀ * Clf * Cπ
    let CΔs := 48 * N * KC2 * cse W * (W.L : ℝ) ^ 6 * (W.toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * (W.L : ℝ)) + (4 + 16 * (W.L : ℝ))) / 4)
    0 ≤ CΔs * CT₀ * γ := by
  intro δD N2 CXinv₀ CT₀ CΔs
  have := c1_nonneg (S := W) (1 / 4) (δD / 2 ^ 4)
  have := c1_nonneg (S := W) (1 / 4) (δD / 2 ^ 3)
  have := c1_nonneg (S := W) (1 / 4) (δ₀ / 2 ^ 18)
  have := c1_nonneg (S := W) (1 / 4) (δD / 4)
  have := cse_nonneg W
  have hN2 : 0 ≤ N2 := by unfold N2 countN2; positivity
  have h1 : 0 ≤ CXinv₀ := mul_nonneg hCinv (by linarith)
  have h2 : 0 ≤ CT₀ := by unfold CT₀; positivity
  have h3 : 0 ≤ CΔs := by unfold CΔs; positivity
  positivity

omit [NeZero N] in
/-- The constants of (i) are nonnegative. -/
lemma useBO_nonneg (W : SeqDom) (N RW : ℕ) {δu θR BD2 BD BL Bt BPP BC BG BF : ℝ} (hθR : 0 ≤ θR) (hBD2 : 0 ≤ BD2)
    (hBD : 0 ≤ BD) (hBL : 0 ≤ BL) (hBt : 0 ≤ Bt) (hBPP : 0 ≤ BPP) (hBC : 0 ≤ BC) (hBG : 0 ≤ BG) (hBF : 0 ≤ BF) :
    let N2 := countN2 W.L RW
    let BGP := gptB W N RW (32 * δu) Bt BPP BC BG BF
    let BPc := 1 + (W.toContSeq).c1 (1 / 4) (2 * δu) * (W.L : ℝ) * N2 * BD * BL
    let θ₁ := useTheta W RW δu θR BGP BD2 BPc
    0 ≤ (W.toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * W.L * N2 * (2 * θ₁) * BG ∧
      0 ≤ (W.toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * W.L * N2 * (2 * θ₁) * BF := by
  intro N2 BGP BPc θ₁
  have := c1_nonneg (S := W) (1 / 4) (2 * δu)
  have := c1_nonneg (S := W) (1 / 4) (δu / 2 ^ 3)
  have hN2 : 0 ≤ N2 := by unfold N2 countN2; positivity
  have hP : 0 ≤ BPc := by unfold BPc; positivity
  have hθ : 0 ≤ θ₁ := useTheta_nonneg W RW hθR (gptB_nonneg W N RW hBt hBPP hBC hBG hBF) hBD2 hP
  exact ⟨by positivity, by positivity⟩

open Classical in
/-- **The body of `UnitSecondEntryStatementT`** on one walk sequence. -/
def USEBody {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) (RW RX : ℕ)
    (ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) : Prop :=
  let 𝔔 := QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  let 𝔔' := QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam'
  let D := (T).ef ⁻¹' (Set.univ : Set (Tor (ellT (T).L (T).mT)))
  let E := LBond T → Mat
  let F1 := Form1 N (SequenceAverages.N0 T)
  let E3x := Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)
  let R := restrS S n Sb
  let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let Gv := fun Φ : Quad T N => GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (aC_ne T)
  let G1 := fun Φ : Quad T N => g1D hG D Φ
  -- the family of `(x + Γ_S(𝐔, 0))^{-1}` of `lem:unit-inverse-walks`(iv)
  ∀ (J₀ : Type) (ω₀ : J₀ → RWalk hD RW) (b₀ : J₀ → ℝ) (K₀ : ℝ → J₀ → Quad T N → E →L[ℂ] E),
    (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CinvU 0 (θU / 8) ω₀ b₀ (K₀ x)) →
    (∀ j Φ, ContinuousOn (fun x => K₀ x j Φ) (Set.Icc 0 γr)) →
    (∀ Φ, Admissible hD RW 𝔔' Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → ∀ σ, goodσ Φ σ →
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧
        (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
          ((x : ℂ) • R + GammaS hG S n Set.univ Φ.U 0 σ Sb) (Inv μ) = R μ ∧
          Inv (((x : ℂ) • R + GammaS hG S n Set.univ Φ.U 0 σ Sb) μ) = R μ) ∧
        IsWalkExpansion (K₀ x) Φ Inv) →
  -- (i)
  (∃ (IW IW' IO IO' : Type) (ωW : IW → RWalk hD RW) (ωW' : IW' → RWalk hD RW) (ωO : IO → RWalk hD RW)
      (ωO' : IO' → RWalk hD RW) (bO : IO → ℝ) (bO' : IO' → ℝ)
      (KW : IW → Quad T N → F1 →L[ℂ] F1) (KW' : IW' → Quad T N → E3x →L[ℂ] F1)
      (KO : IO → Quad T N → F1 →L[ℂ] F1) (KO' : IO' → Quad T N → E3x →L[ℂ] F1),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO bO KO ∧
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO' bO' KO' ∧
    (∃ b : IW ⊕ IO → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωW ωO) b
      (Sum.elim KW KO)) ∧
    (∃ b : IW' ⊕ IO' → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωW' ωO') b
      (Sum.elim KW' KO')) ∧
    ∀ Φ, good Φ →
      IsUnit (ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (aC_ne T) -
        deltaPiD hG D Φ - pcalTD hG D Φ ∘ₗ delta2D hG D Φ ∘ₗ pcalD hG D Φ)) ∧
      IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap (Gv Φ)) ∧
      IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap (Gv Φ ∘ₗ fSource Φ.U)) ∧
      IsWalkExpansion KO Φ (LinearMap.toContinuousLinearMap (G1 Φ - Gv Φ)) ∧
      IsWalkExpansion KO' Φ (LinearMap.toContinuousLinearMap ((G1 Φ - Gv Φ) ∘ₗ fSource Φ.U))) ∧
  -- (ii)
  (∃ (I : Type) (ω : I → RWalk hD RW) (b : I → ℝ) (K : I → Quad T N → E →L[ℂ] E),
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (CI * γ) 0 δI ω b K ∧
    (∀ ι Φ, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) ∧
    (∀ ι Φ, PresLie G (K ι Φ)) ∧
    ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
      IsWalkExpansion K Φ (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb) ∧
      ‖GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb‖ ≤ 1 / 2) ∧
  -- (iii)
  ∃ (J : Type) (ω : J → RWalk hD RW) (b : J → ℝ) (K : ℝ → J → Quad T N → E →L[ℂ] E),
    (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (2 * CinvU) 0 δI ω b (K x)) ∧
    (∀ j Φ, ContinuousOn (fun x => K x j Φ) (Set.Icc 0 γr)) ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (K₀ x j Φ)) →
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (K x j Φ)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, good Φ → ∀ σ, goodσ Φ σ → ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧
      (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
        ((x : ℂ) • R + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (Inv μ) = R μ ∧
        Inv (((x : ℂ) • R + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) μ) = R μ) ∧
      IsWalkExpansion (K x) Φ Inv

/-- **The numbers of `lem:unit-second-entry` on one walk sequence**: the constants of the families and the
conditions on them. -/
def USENum (RW : ℕ) (δ₀ θΓ Cinv Clf Cπ KC2 γ Bw δu θR BD BL Bt BPP BC BF Cq K BTc BUc θU CinvU CI : ℝ) : Prop :=
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let N2 := countN2 (T).L RW
    let CXinv₀ := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD / 4))
    let CT₀ := ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv₀ * Clf * Cπ
    let CΔs := 48 * N * KC2 * cse T * ((T).L : ℝ) ^ 6 * ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * ((T).L : ℝ)) + (4 + 16 * ((T).L : ℝ))) / 4)
    let BD2 := CΔs * CT₀ * γ
    let BG := 2 * Bw
    let BGP := gptB T N RW (32 * δu) Bt BPP BC BG BF
    let BPc := 1 + ((T).toContSeq).c1 (1 / 4) (2 * δu) * ((T).L : ℝ) * N2 * BD * BL
    let θ₁ := useTheta T RW δu θR BGP BD2 BPc
    let BO := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BG
    let BO' := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BF
    let δ₀' := 2 ^ 14 * δu
    let δD' := min (θΓ / 8) (δ₀' / 2 ^ 18 / 4)
    let θZ := ((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18 / 2) * ((T).L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
      (((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * BO * Clf)
    let θZY := ((T).toContSeq).c1 (1 / 4) δD' * ((T).L : ℝ) ^ 2 * N2 * Cinv * θZ
    let BI := ((T).toContSeq).c1 (1 / 4) (δD' / 4) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * Cinv * (2 * θZY)
    let CXinv := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD' / 4))
    let CT' := ((T).toContSeq).c1 (1 / 4) (δD' / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf *
      (BF + BO')
    let δT := δD' / 2 ^ 4
    let E0 := Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)
    let Cj := N * (16 * (Cq * K * (cse T * γ * ((T).L : ℝ) ^ 12 * ((T).toContSeq).c1 (1 / 4) δT * E0)))
    let C := (2 + Real.sqrt N) * 1 *
      (((T).toContSeq).c1 (1 / 4) (δT / 4 / 2) * N2 * BTc *
        (((T).toContSeq).c1 (1 / 4) (δT / 4) * N2 * ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + Cj * CT') * BUc))
    let δ3 := min (δT / 4 / 2 / 2) (θU / 8)
    ((T).toContSeq).c1 (1 / 2) (δu / 2 ^ 3) * N2 * θ₁ ≤ 1 / 2 ∧
    BO ≤ CI * γ ∧ BO' ≤ CI * γ ∧ BG + BO ≤ CI ∧ BF + BO' ≤ CI ∧
    ((T).toContSeq).c1 (1 / 2) (δD' / 4) * N2 * (((T).toContSeq).c1 (1 / 4) δD' * ((T).L : ℝ) ^ 2 * N2 * Cinv *
      (((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18 / 2) * ((T).L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
        (((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * BO * Clf))) ≤ 1 / 2 ∧
    C ≤ CI * γ ∧ countND RW * C * (4 * ((T).toContSeq).c1 (1 / 2) (2 * (δT / 4 / 2 / 2))) ≤ 1 / 2 ∧
    ((T).toContSeq).c1 (1 / 2) (δ3 / 2 / 2) * N2 * (((T).toContSeq).c1 (1 / 4) δ3 * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * C * CinvU) ≤ 1 / 2 ∧
    ((T).toContSeq).c1 (1 / 4) (δ3 / 2 / 2) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * CinvU *
      (2 * (((T).toContSeq).c1 (1 / 4) δ3 * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * C * CinvU)) ≤ CinvU

open Classical in
/-- **`lem:unit-second-entry` on one walk sequence.** -/
theorem use_perS_T {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) {RW RX : ℕ} (h28 : 28 ≤ (T).L)
    (hsep : 27 * ((20 + 2 * RW) * (T).L) ≤ (T).R) (hLT : 10 < (T).L ^ (T).mT) (hM3 : 3 ≤ (T).mM)
    (hn : ∀ l, 4 * SequenceAverages.hS (T) + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS (T)) (T).mT (T).k l)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {ccube cE γ γb δ₀ θΓ aw Clf Bw Cinv Cπ KC2 : ℝ} (hγ : 0 ≤ γ) (hδ₀ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hθΓ : 0 < θΓ)
    (hθδ : θΓ ≤ 2 * δ₀) (hClf : 0 ≤ Clf) (hBw : 0 ≤ Bw) (hCinv0 : 0 ≤ Cinv) (hCπ : 0 ≤ Cπ) (hKC2 : 0 ≤ KC2)
    (hFr : FrameProviderD G hD ccube)
    (hQlie : ∀ Φ : Quad T N, WalkConfig G T Set.univ aw Φ.U → ∀ (x : Form1 N (SequenceAverages.N0 T)) (c : LBond T),
      Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) x) c ∈ G.lieC)
    {bQ bQs : DCube hD → ℝ} {KQ : DCube hD → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (LBond T → Mat)}
    {KQs : DCube hD → Quad T N → (LBond T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hX :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let N2 := countN2 (T).L RW
    let CXinv₀ := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD / 4))
    let CT₀ := ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv₀ * Clf * Cπ
    let CΔs := 48 * N * KC2 * cse T * ((T).L : ℝ) ^ 6 * ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * ((T).L : ℝ)) + (4 + 16 * ((T).L : ℝ))) / 4)
    FamX hD RW G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) sourceKind1 sourceKind1 (CΔs * CT₀ * γ) (-2) (δD / 2 ^ 4 / 4) (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC)
      (fun Φ => LinearMap.toContinuousLinearMap (delta2D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)) ∧
    (∀ Φ, (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ → dirichletG1 hG Set.univ Φ.U Φ.J = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ) ∧
    (∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansion KQ Φ (LinearMap.toContinuousLinearMap (Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) ∧
    IsWalkFamily G (fieldKind1 β) (dataKind T) (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 1 (δ₀ / 4)
      (walkZ hD RW) bQ KQ ∧
    (∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
      IsWalkExpansion KQs Φ (LinearMap.toContinuousLinearMap
        (QseqStar T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U))) ∧
    IsWalkFamily G (dataKind T) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G ccube) Clf 0 (δ₀ / 4)
      (walkZ hD RW) bQs KQs ∧
    (∃ (IGu : Type) (ωGu : IGu → RWalk hD RW) (bGu : IGu → ℝ) (KGu : IGu → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)),
      IsWalkFamily G sourceKind1 (fieldKind1 β) (Qu (hM := hM) (hR := hR) (N := N) G ccube) (2 * Bw) 1 (δ₀ / 4)
        ωGu bGu KGu ∧
      ∀ Φ : Quad T N, Admissible hD RW (Qu (hM := hM) (hR := hR) (N := N) G ccube) Set.univ Φ →
        WalkConfig G T Set.univ aw Φ.U → IsWalkExpansion KGu Φ (LinearMap.toContinuousLinearMap (gvD hG Φ))) ∧
    ∃ (J : Type) (ωY : J → RWalk hD RW) (bY : J → ℝ) (KY : J → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)),
      (∀ j (Φ Φ' : Quad T N), Φ.U = Φ'.U → KY j Φ = KY j Φ') ∧
      (∀ j Φ (f : LBond T → Mat) (c : LBond T), cm c ∉ enl (ωY j).first.1 0 → KY j Φ f c = 0) ∧
      (∀ j, (ωY j).first.2 = RX) ∧
      IsWalkFamily G (dataKind T) (dataKind T) (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) Cinv (-2) (θΓ / 8)
        ωY bY KY ∧
      ∀ Φ, Admissible hD RW (QY (hM := hM) (hR := hR) (N := N) G ccube cE RX) Set.univ Φ →
        WalkConfig G T Set.univ aw Φ.U → ∃ Inv : (LBond T → Mat) →L[ℂ] (LBond T → Mat),
          (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ _ ∧
          Inv.comp (yop T hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ _ ∧ IsWalkExpansion KY Φ Inv)
    -- the old sequence and the walk sequence
    (hnk : n < S.k) (hR2 : 2 * S.L ≤ (T).R) (hRMw : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ))
    (hML : S.L ^ 3 ≤ S.L ^ mw) (hRL : 16 * (T).L ≤ (T).R) (hRMT : 2 * ((T).L : ℝ) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    {cGam cGam' : ℝ} (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX)
    -- (i): the rate `δ_u` and the families of the earlier lemmata on `𝔔_X`
    {δu : ℝ} (hδu : 0 < δu) (hLu : LargeFor (S := T) (32 * δu))
    (hδuD : δu ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4 / 4) (hδuG : 2 * δu ≤ δ₀ / 4)
    (hKu : ∀ Φ : Quad T N, WalkConfig G T Set.univ aw Φ.U →
      IsUnit (ckern (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) (aC_ne T))))
    (hcfg : ∀ Φ : Quad T N, WalkConfig G T Set.univ aw Φ.U → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB (T).toDomSeq, ∀ x ∈ Blk (T).toDomSeq (((T).toDomSeq).sc y) y, Wf T Φ.U y x ∈ G.complexified) ∧
      IsUnit (DeltaC T Φ.U))
    {θR BD BL Bt BPP BC BF : ℝ} (hθR : 0 ≤ θR) (hBD : 0 ≤ BD) (hBL : 0 ≤ BL) (hBt : 0 ≤ Bt) (hBPP : 0 ≤ BPP)
    (hBC : 0 ≤ BC) (hBF : 0 ≤ BF)
    {IR : Type} {ωR : IR → RWalk hD RW} {bR : IR → ℝ} {KR : IR → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hRfam : IsWalkFamily G (fieldKind1 β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) θR 0 δu ωR bR KR)
    (eRfam : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KR Φ
      (LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ deltaPiD hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)))
    {ID IL : Type} {ωDf : ID → RWalk hD RW} {bDf : ID → ℝ} {KDf : ID → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    {ωL : IL → RWalk hD RW} {bL : IL → ℝ} {KL : IL → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)}
    (hDfam : IsWalkFamily G (fieldKind β) sourceKind1 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BD 0 (2 * δu) ωDf bDf KDf)
    (eDfam : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KDf Φ (LinearMap.toContinuousLinearMap (D0L (aC T) Φ.U)))
    (hLfam : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BL 1 (2 * δu) ωL bL KL)
    (eLfam : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KL Φ (LinearMap.toContinuousLinearMap (lamD hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ)))
    {IT IPP : Type} {ωT3 : IT → RWalk hD RW} (W3 : IT → Config N (SequenceAverages.N0 T) → Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    {b3 : Fin 4 → IT → ℝ}
    (hT3 : ∀ μ, IsWalkFamily G sourceKind (divKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Bt 0 (32 * δu) ωT3 (b3 μ)
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC T • W3 j Φ.U * DbwL T Φ.U μ))))
    (eT3 : ∀ μ (Φ : Quad T N), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC T • W3 j Φ.U * DbwL T Φ.U μ))) Φ
      (embC (LinearMap.toContinuousLinearMap (aC T • Gp' (T).toDomSeq Φ.U (Wf T Φ.U) (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) * DbwL T Φ.U μ))))
    {ωPP : IPP → RWalk hD RW} {bPP : IPP → ℝ} {KPP : IPP → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)}
    (hPPf : IsWalkFamily G sourceKind (fieldKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BPP (-1) (32 * δu) ωPP bPP KPP)
    (ePP : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KPP Φ
      (LinearMap.toContinuousLinearMap (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))))))
    {bCf : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q} → ℝ}
    (hCfam : IsWalkFamily G (fieldKind β) (divKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BC 0 (32 * δu) (walkZ hD RW) bCf
      (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1)))
    {IGW : Type} {ωGW : IGW → RWalk hD RW} {bGW : IGW → ℝ} {KGW : IGW → Quad T N → E3 →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hGWf : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BF 1 (2 * δu) ωGW bGW KGW)
    (hGWl : ∀ i, (ωGW i).last.2 = 0)
    (eGW : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T Set.univ aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KGW Φ
      (LinearMap.toContinuousLinearMap (gvD hG Φ ∘ₗ fSource Φ.U)))
    -- (ii): the rates, the unit maps and the one-cube families on `𝔔_{ΓX}`
    (hLD' : LargeFor (S := T) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4))) (hL0' : LargeFor (S := T) (2 ^ 14 * δu))
    {Cq K : ℝ} (hCq : 0 ≤ Cq) (hK : 0 ≤ K)
    (hUω : ∀ ω : RWalk hD RW,
      (∀ Φ, Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) ω.X Φ → ∀ c : Cc,
        LayerBump.initialFine (oldSeq S n) (lbc hnk c) ∈ enl (S := T) ω.first.1 0 →
        ‖qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) c.1‖ ≤ Cq ∧
        ∀ B B' : Fm, ‖Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) B B'
          (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)‖ ≤
          K * normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B *
            normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B') ∧
      (∀ (U : Config N (SequenceAverages.N0 T))
        (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
          Form1 N (SequenceAverages.N0 T)) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
          Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))),
        Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) ω.X (Quad.move U v) → ∀ c : Cc,
        LayerBump.initialFine (oldSeq S n) (lbc hnk c) ∈ enl (S := T) ω.first.1 0 →
        AnalyticAt ℂ (fun w => qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c.1) 0 ∧
        ∀ B X : Fm, AnalyticAt ℂ (fun w => Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
          B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) 0))
    {ωTc ωUc : DCube hD → RWalk hD RW} {BTc BUc : ℝ} (hBTc : 0 ≤ BTc) (hBUc : 0 ≤ BUc)
    (hTc : IsWalkFamily G (dataKind T) (dataKind T) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) BTc 0 (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4)
      ωTc (fun _ => BTc) (fun q Φ => (hMul (hsq hD q.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (hUc : IsWalkFamily G (dataKind T) (dataKind T) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) BUc 0 (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4)
      ωUc (fun _ => BUc) (fun q Φ => (hMul (hsq hD q.1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    -- (iii)
    {rM γr CinvU θU : ℝ} (hγr : 0 < γr) (hCinvU : 0 ≤ CinvU) (hθU : 0 < θU)
    (hL3 : LargeFor (S := T) (min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8)))
    {CI δI : ℝ} (hδI1 : δI ≤ δu / 16)
    (hδI2 : δI ≤ min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2)
    (hδI3 : δI ≤ min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8) / 2 / 2 / 2)
    (hnum : USENum (N := N) mw hmw hC RW δ₀ θΓ Cinv Clf Cπ KC2 γ Bw δu θR BD BL Bt BPP BC BF Cq K BTc BUc θU CinvU CI) :
    USEBody mw hmw hC hG hD RW RX ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI Sb
 := by
  obtain ⟨hθu, h1, h2, h3, h4, hsm', hCI, hhalf, hθ3, hsm3⟩ := hnum
  let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
  let N2 := countN2 (T).L RW
  let CXinv₀ := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD / 4))
  let CT₀ := ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv₀ * Clf * Cπ
  let CΔs := 48 * N * KC2 * cse T * ((T).L : ℝ) ^ 6 * ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
    Real.exp ((2 * (2 + 16 * ((T).L : ℝ)) + (4 + 16 * ((T).L : ℝ))) / 4)
  let BD2 := CΔs * CT₀ * γ
  let BG := 2 * Bw
  let BGP := gptB T N RW (32 * δu) Bt BPP BC BG BF
  let BPc := 1 + ((T).toContSeq).c1 (1 / 4) (2 * δu) * ((T).L : ℝ) * N2 * BD * BL
  let θ₁ := useTheta T RW δu θR BGP BD2 BPc
  let BO := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BG
  let BO' := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BF
  let δ₀' := 2 ^ 14 * δu
  let δD' := min (θΓ / 8) (δ₀' / 2 ^ 18 / 4)
  let θZ := ((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18 / 2) * ((T).L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
    (((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * BO * Clf)
  let θZY := ((T).toContSeq).c1 (1 / 4) δD' * ((T).L : ℝ) ^ 2 * N2 * Cinv * θZ
  let BI := ((T).toContSeq).c1 (1 / 4) (δD' / 4) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * Cinv * (2 * θZY)
  let CXinv := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD' / 4))
  let CT' := ((T).toContSeq).c1 (1 / 4) (δD' / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf *
    (BF + BO')
  let δT := δD' / 2 ^ 4
  let E0 := Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)
  let Cj := N * (16 * (Cq * K * (cse T * γ * ((T).L : ℝ) ^ 12 * ((T).toContSeq).c1 (1 / 4) δT * E0)))
  let C := (2 + Real.sqrt N) * 1 *
    (((T).toContSeq).c1 (1 / 4) (δT / 4 / 2) * N2 * BTc *
      (((T).toContSeq).c1 (1 / 4) (δT / 4) * N2 * ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + Cj * CT') * BUc))
  let δ3 := min (δT / 4 / 2 / 2) (θU / 8)
  delta USEBody
  intro 𝔔 𝔔' D E F1 E3x R good goodσ Gv G1 J₀ ω₀ b₀ K₀ hK₀ hc₀ hI₀
  have sXY : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r := fun q r Φ h => qXT_sub_qY q r h
  have sYu : ∀ q r Φ, Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r := fun q r Φ h => qY_sub_qu q r h
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := T) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := T)
  have dk := dataKind_isBlockNorm (N := N) (walkSeq S n mw hmw hC) (L_le_RM hR)
  obtain ⟨hD2, hd, eQ, hQu, eQs, hQsu, ⟨IGu, ωGu, bGu, KGu, hGu, eGu⟩, J, ωY, bY, KY, hindK, hsuppK, hfirstK,
    hKf, hInv⟩ := hX
  have sXG : ∀ q r Φ, Φ ∈ 𝔔 q r → Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r :=
    fun q r Φ h => qGamXT_sub_qXT hRW0 hRWX q r h
  have hgX : ∀ Φ, good Φ → (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T Set.univ aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ := fun Φ h => ⟨h.1.of_sub sXG, h.2.1, h.2.2.1, h.2.2.2⟩
  have sXu : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r := fun q r Φ h => sYu q r Φ (sXY q r Φ h)
  have hGX := (hGu.mono_dom sXu).mono_rate sk1.nonneg hδuG
  -- (i)
  obtain ⟨hI, hOfam, hWfam⟩ := use_i_X mw hmw hC hG hD h28 hsep β (cGam := cGam) (cGam' := cGam') hRW0 hRWX hδu hLu
    hKu hcfg (hD2.mono_rate sk1.nonneg hδuD) hRfam eRfam hDfam eDfam hLfam eLfam W3 hT3 eT3 hPPf ePP hCfam hGX
    (fun Φ h => eGu Φ (h.1.of_sub sXu) h.2.1)
    hGWf hGWl eGW hδI1 hθu h1 h2 h3 h4
  -- the constants of (ii)
  have hBG : 0 ≤ BG := mul_nonneg (by norm_num) hBw
  obtain ⟨hBO, hBO'⟩ := useBO_nonneg T N RW (δu := δu) hθR
    (useBD2_nonneg T N RW (δ₀ := δ₀) (θΓ := θΓ) hCinv0 hClf hCπ hKC2 hγ) hBD hBL hBt hBPP hBC hBG hBF
  -- (ii) and (iii)
  have hQr : δ₀' / 4 ≤ δ₀ / 4 := by
    have hD1 : min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) ≤ δ₀ / 2 ^ 18 / 4 := min_le_right _ _
    have hu : δu ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4 / 4 := hδuD
    show 2 ^ 14 * δu / 4 ≤ δ₀ / 4
    linarith only [hD1, hu, hδ₀]
  have sGu : ∀ q r Φ, Φ ∈ 𝔔 q r → Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r :=
    fun q r Φ h => sXu q r Φ (sXG q r Φ h)
  obtain ⟨hII, hIII⟩ := use_ii_X mw hmw hC hD hnk hn hR2 hRMw hML hRL (L_le_RM hR) hM3 hLT hG β hβ0 hβ1 hγ hFr
    (fun q Φ h => qGamXT_sub_qXT hRW0 hRWX q 0 h) (fun q r Φ h => qXT_reset q r Φ (sXG q r Φ h)) h28 hsep hRMT
    (P := good) (fun Φ h => h.1) (fun Φ h x c => hQlie Φ h.2.1 x c) (fun Φ h => hd Φ (hgX Φ h))
    (by show (0 : ℝ) < 2 ^ 14 * δu; positivity) hθΓ hCinv0 hClf hBO (add_nonneg hBF hBO') hLD' hL0' hsm'
    ⟨_, _, _, _, ((hQu.mono_dom sGu).mono_rate fk1.nonneg hQr), fun Φ h => eQ Φ (h.1.of_sub sGu)⟩
    (hOfam.congr rfl rfl (by show δu / 16 = 2 ^ 14 * δu / 2 ^ 18; ring) fun _ _ => rfl)
    ⟨_, _, _, _, ((hQsu.mono_dom sGu).mono_rate dk.nonneg hQr), fun Φ h => eQs Φ (h.1.of_sub sGu)⟩
    (hWfam.congr rfl rfl (by show δu / 16 = 2 ^ 14 * δu / 2 ^ 18; ring) fun _ _ => rfl)
    hKf hindK (fun Φ h => hInv Φ (h.1.of_sub (fun q r Φ h => sXY q r Φ (sXG q r Φ h))) h.2.1)
    hsuppK (fun κ => Or.inr (hfirstK κ)) hCq hK hUω hBTc hBUc hTc hUc Sb hSb
    (fun q r Φ h => qGamXT_sub_qGam' q r h) (fun Φ h => h.2.1) hγr hCinvU hθU ω₀ b₀ K₀ hK₀ hc₀ hI₀ hδI2 hδI3
    (by linarith only [hθδ, hδ1]) hL3 hCI hhalf hθ3 hsm3
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨IW, IW', IO, IO', ωW, ωW', ωO, ωO', bO, bO', KW, KW', KO, KO', f1, f2, f3, f4, f5⟩ := hI
    refine ⟨IW, IW', IO, IO', ωW, ωW', ωO, ωO', bO, bO', KW, KW', KO, KO', f1, f2, f3, f4, fun Φ hΦ => ?_⟩
    obtain ⟨u1, u2, u3, u4, u5⟩ := f5 Φ hΦ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show D = (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) from rfl]
      exact u1
    · exact u2
    · exact u3
    · rw [show G1 Φ = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ from rfl]
      exact u4
    · rw [show G1 Φ = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) Φ from rfl]
      exact u5
  · exact hII
  · exact hIII

end WalkFamilies
end CoreLean

end
