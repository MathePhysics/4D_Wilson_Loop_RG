module

public import CoreLean.WalkDirichletConvergence
public import CoreLean.WalkDirichletRegularity
public import CoreLean.WalkDirichletWideTransport
public import CoreLean.WalkVectorDirichletWideKernel
public import CoreLean.WalkVectorDirichletWideLeftL2
public import CoreLean.WalkPhysicalBlockBounds
public import CoreLean.WalkScalarCommonStep
public import CoreLean.WalkScalarDirichletTransposeSeries

@[expose] public section

/-! Common configurations and geometric thresholds for the three Dirichlet series. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators CompressedInverse BlockCalc PairConcrete SequenceSymmetry
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "clm" => LinearMap.toContinuousLinearMap

-- The same retained extension supplies the small cube fields and averaged transports.
/-- The actual block inverse series under wide Dirichlet boundary regularity. -/
theorem retained_block_inverse_series_of_boundary (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ ∃ a_w C₁ : ℝ, 0 < a_w ∧ 0 ≤ C₁ ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
        21 * L ≤ S.L ^ (e - m') →
        (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
        WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
          LatticeKappa.IsGField G U₀ →
          (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
        ∀ (A : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
        ∀ U : Config N (SequenceAverages.N0 S),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
          (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
          let D := S.ef ⁻¹' ΩD
          let V := fun μ x => expU (Complex.I • truncD S D A μ x) * U₀ μ x
          let H := hCDir (N := N) S hM hR hD
          let Lq := blockDirichletLocalInv hM hR hme heM hD hG V
          let E := clm (blockSiteCorner hG S D)
          let C₀ := clm (WalkIdentities.G0 H Lq)
          let R := clm (-∑ q, WalkIdentities.RCterm' (blockSiteOp hG S D V)
            (blockDirichletMixed hM hR hme heM hD hG V q)
            (blockDirichletLocalOp hM hR hme heM hD hG V q) (chiq hM hR q) (H q) (Lq q))
          ‖R * E‖ < 1 ∧ HasSum (fun n : ℕ => C₀ * E * (R * E) ^ n * E) (clm (blockSiteInverse hG S D V)) ∧
          BB (fun y => SequenceAverages.a0 S * aB S y) (dB S) (blockSiteInverse hG S D V) (nrmD S) (nrmD S)
            Finset.univ Finset.univ (96 * (Real.sqrt N * (2 / xiC N))) (-4) (thetaC S N / 4) ∧
          BB (aB S) (dB S) (fun f => (R * E) f) (nrmD S) (nrmD S) Finset.univ Finset.univ
            (dirichletBlockRemainderKernelConstant S N C₁ / (S.L : ℝ) ^ S.mM) 0 (thetaC S N / 2) := by
  obtain ⟨m₀, e₀, m_w, hm₀, a, C₁, ha, hC₁, hBlock⟩ :=
    block_inverse_dirichlet_weighted_with_remainder G hGc hG hconn L hL
  obtain ⟨aT, haT, hTrans⟩ := retained_walk_average_transports_of_boundary ((L - 1) / 2) (by omega)
    G hGc hG hconn L hL
  let C := 20 * (L : ℝ) ^ 3
  let aw := min aT (min ((1 / 32) / C) (a / (18 * (L : ℝ) ^ 2 * C)))
  have hC : 0 < C := by dsimp only [C]; positivity
  have haw : 0 < aw := lt_min haT (lt_min (by positivity) (by positivity))
  refine ⟨m₀, e₀, m_w, hm₀, aw, C₁, haw, hC₁, ?_⟩
  intro S hSL hM hR e m' hme heM hTor he hm he₀ hmw hRe hn hRM ΩD hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hA α₁ hα₁ hAreg U hU hSmall
  have hSmall' : (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ min ((1 / 32) / (20 * (S.L : ℝ) ^ 3))
      (a / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    simpa only [C, hSL] using hSmall.trans (min_le_right aT _)
  obtain ⟨V, hCanonical, hAgree, hGroup, hAd, hβ₀, hβ₁, hβ, hαA, hCube⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hTor hRM hD hWide U₀ hU₀ hα₀ hα₁
      ha hReg A hA hAreg U hU hSmall'
  let D := S.ef ⁻¹' ΩD
  have hV (μ x) (hx : x ∈ nearD S D) := (hAgree μ x hx).symm.trans (hU μ x hx)
  have hHalf : SequenceAverages.hS S = (L - 1) / 2 := by simp only [SequenceAverages.hS, hSL]
  obtain ⟨hWS, hComm, hWT⟩ := hTrans S hSL hHalf hM hR hme heM hRM hn hD hWide U₀ α₀ hα₀ hU₀ hReg
    A hA α₁ hα₁ hAreg V hGroup hV (hSmall.trans (min_le_left _ _))
  let β₀ := 20 * (S.L : ℝ) ^ (S.mM + 3) * α₀
  let β₁ := (S.L : ℝ) ^ 2 * α₁
  have hblock := hBlock S hSL hM hR hme heM he he₀ hm hRe hmw hD hWide V V
    (fun _ _ _ => rfl) β₀ β₁ hβ₀ hβ₁ hβ hαA hCube hComm hAd
    (fun y hy x _ => hWS y hy x) (fun q hq y hy x _ => (hWT q hq).1 y hy x) (fun q hq => (hWT q hq).2)
  have hphysical := block_inverse_physical_bound_of_weighted S hG D V
    (Bsf := Real.sqrt N * (2 / xiC N)) (δ := 8 * thetaC S N) le_rfl
    (show (8 * thetaC S N) / 32 ≤ thetaC S N / 4 by linarith only) hblock.2.2.2.2.2.1
  have hRate : (8 * thetaC S N) / 32 = thetaC S N / 4 := by ring
  rw [hRate] at hphysical
  intro D' V' H Lq E C₀ R
  change V = V' at hCanonical
  subst V
  exact ⟨hblock.1, hblock.2.2.1, hphysical, hblock.2.2.2.2.2.2⟩

/-- Absolute convergence, common coefficients and rates, and the remainder
bounds for the three actual compressed Dirichlet series. -/
def RetainedWalkSeriesClaims (L : ℕ) (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (V : Config N (SequenceAverages.N0 S)) (δ_sf B_sf C_w : ℝ) : Prop :=
  let Sites := Site (SequenceAverages.N0 S) → Mat
  let Forms := Form1 N (SequenceAverages.N0 S)
  let D := S.ef ⁻¹' ΩD
  let H := hCDir (N := N) S hM hR hD
  let Pₛ : Module.End ℂ Sites := piD D
  let Δₛ := DeltaS S.toDomSeq V (Wf S V)
  let Gₛ := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD V q)
  let Aₛ := WalksG.G0 H Gₛ
  let Rₛ := clm (Pₛ * WalksG.Rp Δₛ H Gₛ * Pₛ)
  let E := clm (blockSiteCorner hG S D)
  let Lq := blockDirichletLocalInv hM hR hme heM hD hG V
  let ABlock := clm (WalkIdentities.G0 H Lq) * E
  let RBlock := clm (-∑ q, WalkIdentities.RCterm' (blockSiteOp hG S D V)
    (blockDirichletMixed hM hR hme heM hD hG V q)
    (blockDirichletLocalOp hM hR hme heM hD hG V q) (chiq hM hR q) (H q) (Lq q)) * E
  let Pᵥ : Module.End ℂ Forms := piF1 hG D
  let Δᵥ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  let Hᵥ := fun q => HL (hWDir S hM hR hD q)
  let Gᵥ := vectorCubeGreen hM hR hme heM hD hG V
  let Aᵥ := WalkIdentities.G0 Hᵥ Gᵥ
  let Rᵥ := clm (Pᵥ * WalkIdentities.RG (Asop S hG V) (Asop S hG V - Δᵥ)
    (vectorCubeProjectionPart hM hR hme heM hD hG V) Hᵥ Gᵥ * Pᵥ)
  2 * (5 ^ 4 + 3 ^ 4 + (2 * (L : ℝ) + 3) ^ 4) * C_w ≤ (L : ℝ) ^ S.mM ∧
  δ_sf ≤ dsf0 S / 8 ∧
  (∀ y z : Bp S, aB S z ≤ S.L * Real.exp (δ_sf / 2 ^ (20 : ℕ) * dB S y z) * aB S y) ∧
  BB (fun y => SequenceAverages.a0 S * aB S y) (dB S)
    (blockSiteInverse hG S D V) (nrmD S) (nrmD S) Finset.univ Finset.univ (96 * B_sf) (-4) (δ_sf / 32) ∧
  (∀ p, SummableIn p (fun n => clm Aₛ * Rₛ ^ n) (clm (cinv Pₛ Δₛ))) ∧
  (∀ p, SummableIn p (fun n => ABlock * RBlock ^ n * E) (clm (blockSiteInverse hG S D V))) ∧
  (∀ p, SummableIn p (fun n => clm Aᵥ * Rᵥ ^ n) (clm (cinv Pᵥ Δᵥ))) ∧
  (∀ (p : Bp S) (f : Sites) {m : ℝ}, 0 ≤ m → (∀ x, ‖f x‖ ≤ m) →
    (∀ x, bc S.toDomSeq x ≠ p.1 → f x = 0) → ∀ x,
    (∀ q, x ∈ D → ‖(WalksG.Kp Δₛ (H q) * Gₛ q * H q) f x‖ ≤
      C_w / (S.L : ℝ) ^ S.mM * Real.exp (-(δ_sf * S.dF (bc S.toDomSeq x) p.1)) * m) ∧
    ‖Rₛ f x‖ ≤ C_w / (S.L : ℝ) ^ S.mM *
      Real.exp (-(δ_sf / 2 * S.dF (bc S.toDomSeq x) p.1)) * m) ∧
  (∀ (y z : Bp S) (Z : Mat),
    ‖RBlock (Pi.single z.1 ((((SequenceAverages.a0 S * aB S z) ^ (-4 : ℤ) : ℝ) : ℂ) • Z)) y.1‖ ≤
      C_w / (S.L : ℝ) ^ S.mM * (SequenceAverages.a0 S * aB S z) ^ (-4 : ℤ) *
        Real.exp (-(δ_sf / 16 * dB S y z)) * ‖Z‖) ∧
  (∀ (p : Bp S) (J : Forms) {m : ℝ}, 0 ≤ m → (∀ i x, ‖J i x‖ ≤ m) →
    (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) → ∀ i x,
    let Rt : Module.End ℂ Forms := ∑ q, Pᵥ * vectorDirichletFactorT hG hM hR hme heM hD V q * Pᵥ
    let b := C_w / (S.L : ℝ) ^ S.mM * Real.exp (-(δ_sf / 2 ^ (11 : ℕ) * S.dF (bc S.toDomSeq x) p.1))
    ‖Rᵥ J i x‖ ≤ b * m ∧ ‖Rt J i x‖ ≤ b * m) ∧
  (∀ f : Forms, √(∑ x, SequenceAverages.a0 S ^ 4 * ∑ i, hs2 (Rᵥ f i x)) ≤
    (1 / 2) * √(∑ x, SequenceAverages.a0 S ^ 4 * ∑ i, hs2 (f i x))) ∧
  ScalarTransposeSeriesClaims hM hR hme heM hD V ∧
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, 0, 1, D⟩
  UnitG' S hG d ∧ UnitMD S hG d ∧ IsUnit (ckern Pᵥ Δᵥ) ∧ IsUnit (ckern Pₛ Δₛ)

/-- The three operators inverted by the retained walk series are units on
their respective retained spaces, at the same field and thresholds. -/
theorem RetainedWalkSeriesClaims.units {L : ℕ} {S : SeqDom}
    {G : GaugeGroup N} {hG : G.LieInput} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {e m' : ℕ} {hme : m' + 1 ≤ e} {heM : e + 1 ≤ S.mM}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}
    {V : Config N (SequenceAverages.N0 S)} {δ B C : ℝ}
    (h : RetainedWalkSeriesClaims L S hG hM hR hme heM hD V δ B C) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, 0, 1, S.ef ⁻¹' ΩD⟩
    UnitG' S hG d ∧ UnitMD S hG d ∧
      IsUnit (ckern (piF1 hG d.ΩD) (DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hG', hM', hG, _⟩ := h
  exact ⟨hG', hM', hG⟩

/-- The unprojected scalar kernel used to identify the walk inverse
with the physical inverse is invertible at the same thresholds. -/
theorem RetainedWalkSeriesClaims.scalarKernelUnit {L : ℕ} {S : SeqDom}
    {G : GaugeGroup N} {hG : G.LieInput} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {e m' : ℕ} {hme : m' + 1 ≤ e} {heM : e + 1 ≤ S.mM}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}
    {V : Config N (SequenceAverages.N0 S)} {δ B C : ℝ}
    (h : RetainedWalkSeriesClaims L S hG hM hR hme heM hD V δ B C) :
    IsUnit (ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq V (Wf S V))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUnit⟩ := h
  exact hUnit

/-- Enlarging the small-field constant preserves the shared series
claims and the exact factor (96) in the physical block bound. -/
theorem RetainedWalkSeriesClaims.mono_block_coefficient (L : ℕ) (S : SeqDom)
    {G : GaugeGroup N} (hG : G.LieInput) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (V : Config N (SequenceAverages.N0 S)) {δ B B' C : ℝ} (hB : B ≤ B')
    (h : RetainedWalkSeriesClaims L S hG hM hR hme heM hD V δ B C) :
    RetainedWalkSeriesClaims L S hG hM hR hme heM hD V δ B' C := by
  obtain ⟨hsize, hδ, hSpacing, hBlock, hS, hC, hG', hR₁, hR₂, hR₃, hL2⟩ := h
  refine ⟨hsize, hδ, hSpacing, ?_, hS, hC, hG', hR₁, hR₂, hR₃, hL2⟩
  intro f y
  refine ⟨(hBlock f y).1, fun hy => ((hBlock f y).2 hy).trans ?_⟩
  have ha : 0 ≤ (SequenceAverages.a0 S * aB S y) ^ (-4 : ℤ) := by unfold aB; positivity
  have hf : 0 ≤ ∑ z : Bp S, Real.exp (-(δ / 32 * dB S y z)) * nrmD S f z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (by norm_num)) ha) hf

-- All three series use the same canonical field on the retained lattice.
/-- Common wide-field thresholds for the actual scalar, block, and vector
Neumann series, with a shared small-field rate and physical block coefficient. -/
theorem retained_walk_common_series (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L)
    {a_sf δ_base B_base : ℝ} (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ m₀ e₀ m_w : ℕ, 2 ≤ m₀ ∧ 3 ≤ m_w ∧ ∃ a_w δ_sf B_sf C_w C₁ C₂ : ℝ,
      0 < a_w ∧ a_w ≤ a_sf ∧ 0 < δ_sf ∧ δ_sf ≤ δ_base ∧ B_base ≤ B_sf ∧ 0 < B_sf ∧ 0 < C_w ∧
      0 ≤ C₁ ∧ (∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) ∧
      0 ≤ C₂ ∧ (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|)) ∧
      (∀ S : SeqDom, S.L = L → ∀ α ≤ (1 : ℝ),
        let δ := dsf0 S
        let M := (S.L : ℝ) ^ S.mM
        let c := (S.toContSeq).c1 (3 / 8) δ
        let c' := (S.toContSeq).c1 (7 / 16) δ
        Cw S N δ α C₁ C₂ * c' ≤ C_w ∧ Cw S N δ α C₁ C₂ * c ≤ C_w ∧
        bSE S S N δ C₁ C₂ * M * c ≤ C_w ∧
        scalarWalkInteriorL2Coeff S N δ C₁ C₂ * M * c ≤ C_w ∧
        scalarWalkLastL2Coeff S N δ C₁ C₂ * M * c ≤ C_w) ∧
      ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
        21 * L ≤ S.L ^ (e - m') →
        (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD),
        WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
          LatticeKappa.IsGField G U₀ →
          (S.toDomSeq).RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
        ∀ (A : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
        ∀ U : Config N (SequenceAverages.N0 S),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U μ x = expU (Complex.I • A μ x) * U₀ μ x) →
          (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a_w →
          RetainedWalkSeriesClaims L S hG hM hR hme heM hD
            (fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x) δ_sf B_sf C_w := by
  classical
  obtain ⟨C₁, hC₁, hLip⟩ := prof_lip
  obtain ⟨C₂, hC₂, hSecond⟩ := prof_second
  by_cases hExists : ∃ S : SeqDom, S.L = L
  swap
  · exact ⟨2, 0, 3, le_rfl, le_rfl, a_sf, δ_base, max B_base 1, 1, C₁, C₂,
      ha_sf, le_rfl, hδ_base, le_rfl, le_max_left _ _, one_pos.trans_le (le_max_right _ _), one_pos,
      hC₁, hLip, hC₂, hSecond,
      fun S hSL => (hExists ⟨S, hSL⟩).elim,
      fun S hSL => (hExists ⟨S, hSL⟩).elim⟩
  obtain ⟨S₀, hS₀⟩ := hExists
  obtain ⟨mS, mwS, hmS, aS, CS, haS, hCS, hScalar⟩ := scalar_dirichlet_series_of_boundary G hGc hG hconn L hL
  obtain ⟨mB, eB, mwB, hmB, aB₀, C₁B, haB, _, hBlock⟩ :=
    retained_block_inverse_series_of_boundary G hGc hG hconn L hL
  obtain ⟨mV, eV, mwV, hmV, hmwV, aV, rV, CV, cV, haV, hrV, hCV, hcV, hVector⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mT, eT, mwT, _, _, aT, rT, CT, _, haT, hrT, hCT, _, hTranspose⟩ :=
    retained_vector_walk_transposed_remainder G hGc hG hconn L hL
  obtain ⟨m₂, e₂, mw₂, _, _, a₂, ha₂, hL2⟩ :=
    retained_vector_walk_left_series_and_remainder_l2 G hGc hG hconn L hL
  let m₀ := max mS (max mB (max mV (max mT m₂)))
  let e₀ := max eB (max eV (max eT e₂))
  let aw := min aS (min aB₀ (min aV (min aT (min a₂ a_sf))))
  have hθpos := thetaC_pos S₀ N
  obtain ⟨δ, hδ, hδbase, _, hδblock, _, hδblockR, hδvec⟩ := common_walk_decay_of_rates
    (rScalar := dsf0 S₀ / 4) (rBlock := thetaC S₀ N / 4) (rVector := rV)
    (rBlockRem := thetaC S₀ N / 2) (rVectorRem := min rV rT)
    hδ_base (by have := dsf0_pos S₀; positivity) (by positivity) hrV (by positivity) (lt_min hrV hrT)
  let Bsf := max B_base (Real.sqrt N * (2 / xiC N))
  let CB := dirichletBlockRemainderKernelConstant S₀ N C₁B
  obtain ⟨Cstep, hCstep, hSteps⟩ := exists_scalar_walk_common_step_envelope L N 1 C₁ C₂ hC₂
  let Ckernel := max (48 * CS) (max CB (max CV CT))
  let Cw := max Cstep Ckernel
  have haw : 0 < aw := lt_min haS (lt_min haB (lt_min haV (lt_min haT (lt_min ha₂ ha_sf))))
  have haw_sf : aw ≤ a_sf := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hCwpos : 0 < Cw := hCstep.trans_le (le_max_left _ _)
  have hCw := hCwpos.le
  have hBsfpos : 0 < Bsf := by
    have hNp : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    exact (by unfold xiC; positivity : 0 < Real.sqrt N * (2 / xiC N)).trans_le (le_max_right _ _)
  have hKernel : Ckernel ≤ Cw := le_max_right _ _
  have hStep : Cstep ≤ Cw := le_max_left _ _
  obtain ⟨ms, hms, hsize⟩ := common_walk_size_of_rate L hL (δ := δ) (Cw := Cw) (Mbase := 0) hδ
  let mw := max ms (max mwS (max mwB (max mwV (max mwT mw₂))))
  clear_value Cw
  refine ⟨m₀, e₀, mw, hmS.trans (le_max_left _ _), hms.trans (le_max_left _ _), aw, δ, Bsf, Cw, C₁, C₂,
    haw, haw_sf, hδ, hδbase, le_max_left _ _, hBsfpos, hCwpos, hC₁, hLip, hC₂, hSecond, ?_, ?_⟩
  · intro S hSL α hα
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hSteps S hSL α hα
    exact ⟨h₁.trans hStep, h₂.trans hStep, h₃.trans hStep, h₄.trans hStep, h₅.trans hStep⟩
  intro S hSL hM hR e m' hme heM hTor he hm he₀ hmw hRe hn hRM ΩD hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hA α₁ hα₁ hAreg U hU hSmall
  simp only [m₀, max_le_iff] at hm
  simp only [e₀, max_le_iff] at he₀
  simp only [mw, max_le_iff] at hmw
  simp only [aw, le_min_iff] at hSmall
  rcases hm with ⟨hmS', hmB', hmV', hmT', hm₂'⟩
  rcases he₀ with ⟨heB', heV', heT', he₂'⟩
  rcases hmw with ⟨hmwSize, hmwS', hmwB', hmwV', hmwT', hmw₂'⟩
  rcases hSmall with ⟨hSmallS, hSmallB, hSmallV, hSmallT, hSmall₂, _⟩
  obtain ⟨V, hCanonical, hAgree, hvNorm, hvUnit, hvInv, _, _, hvR, _, hsUnit, hbUnit⟩ :=
    hVector S hSL hM hR hme heM hTor he hmV' heV' hmwV' hRe hn hRM hD hWide
      U₀ α₀ hα₀ hU₀ hReg A hA α₁ hα₁ hAreg U hU hSmallV
  have hV (μ x) (hx : x ∈ nearD S (S.ef ⁻¹' ΩD)) := (hAgree μ x hx).symm.trans (hU μ x hx)
  obtain ⟨hsNorm, hsKernelUnit, hsInv, hsR⟩ := hScalar S hM hR hme heM hSL hmwS' hTor he hmS' hRe hRM hD hWide
    U₀ α₀ hα₀ hU₀ hReg A hA α₁ hα₁ hAreg V hV hSmallS
  have hblock := hBlock S hSL hM hR hme heM hTor he hmB' heB' hmwB' hRe
    hn hRM hD hWide U₀ α₀ hα₀ hU₀ hReg A hA α₁ hα₁ hAreg U hU hSmallB
  obtain ⟨VT, hVT, _, _, _, _, _, htR⟩ := hTranspose S hSL hM hR hme heM hTor he hmT' heT' hmwT'
    hRe hn hRM hD hWide U₀ α₀ hα₀ hU₀ hReg A hA α₁ hα₁ hAreg U hU hSmallT
  obtain ⟨V₂, hV₂, _, _, _, hvL2⟩ := hL2 S hSL hM hR hme heM hTor he hm₂' he₂' hmw₂'
    hRe hn hRM hD hWide U₀ α₀ hα₀ hU₀ hReg A hA α₁ hα₁ hAreg U hU hSmall₂
  unfold RetainedWalkSeriesClaims
  intro Sites Forms D H Pₛ Δₛ Gₛ Aₛ Rₛ E Lq ABlock RBlock Pᵥ Δᵥ Hᵥ Gᵥ Aᵥ Rᵥ
  let V' : Config N (SequenceAverages.N0 S) := fun μ x => expU (Complex.I • truncD S (S.ef ⁻¹' ΩD) A μ x) * U₀ μ x
  change V = V' at hCanonical
  subst V
  change VT = V' at hVT
  subst VT
  change V₂ = V' at hV₂
  subst V₂
  have hbbNorm : ‖RBlock‖ < 1 := hblock.1
  have hbbSum : HasSum (fun n : ℕ => ABlock * RBlock ^ n * E) (clm (blockSiteInverse hG S D V')) := hblock.2.1
  have hConv := dirichlet_walk_series_converge hM hR hme heM hD hG V' hsNorm hsInv hbbNorm hbbSum hvNorm hvInv
  obtain ⟨_, hCount, hSize⟩ := hsize S.mM hmwSize
  have hRM' : 2 ^ (20 : ℕ) * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [hSL, Nat.cast_mul, Nat.cast_pow]
    have hR₀ : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
    exact hSize.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hR₀) hδ.le)
  have hθ : thetaC S₀ N = thetaC S N := by
    have hc (T : SeqDom) : T.toContSeq.L = T.L := rfl
    simp only [thetaC, dsf0, kappaB, CG2, Cv, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc]
    rw [hS₀, hSL]
  rw [hθ] at hδblock hδblockR
  have hRate : δ / 32 ≤ thetaC S N / 4 := hδblock
  have hBB := hblock.2.2.1
  have hBB' : BB (fun y => SequenceAverages.a0 S * aB S y) (dB S)
      (blockSiteInverse hG S D V') (nrmD S) (nrmD S) Finset.univ Finset.univ (96 * Bsf) (-4) (δ / 32) := by
    intro f y
    refine ⟨(hBB f y).1, fun hy => ((hBB f y).2 hy).trans ?_⟩
    have hf : 0 ≤ ∑ z : Bp S, Real.exp (-(thetaC S N / 4 * dB S y z)) * nrmD S f z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hBsf : 0 ≤ Bsf := (by unfold xiC; positivity : 0 ≤ Real.sqrt N * (2 / xiC N)).trans (le_max_right _ _)
    refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      (by unfold aB; positivity)) (Finset.sum_le_sum fun z _ => ?_) hf (by unfold aB; positivity)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hRate
      (S.dF_nonneg y.1 z.1)))) (norm_nonneg _)
  have hK (b c r t d : ℝ) (hbc : b ≤ c) (hc : 0 ≤ c) (hrt : t ≤ r) (hd : 0 ≤ d) :
      b / (S.L : ℝ) ^ S.mM * Real.exp (-(r * d)) ≤ c / (S.L : ℝ) ^ S.mM * Real.exp (-(t * d)) :=
    mul_le_mul (div_le_div_of_nonneg_right hbc (by positivity))
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hrt hd)))
      (Real.exp_pos _).le (div_nonneg hc (by positivity))
  have hδSmall : δ ≤ dsf0 S / 8 := by
    have h := min_le_left (1 / 64 * dsf0 S) (min (1 / 4 * dsf0 S / 2)
      (xiC N * (1 / 4 * dsf0 S) / (6 * (kappaB S N (dsf0 S) + 1) *
        ((S.toContSeq).c1 (1 / 2) (1 / 8 * dsf0 S) + 1))))
    change thetaC S N ≤ _ at h
    linarith only [h, hδblock]
  have hδs : δ ≤ 7 / 8 * dsf0 S := by have hp := dsf0_pos S; linarith only [hδSmall, hp]
  have hCS48 : 48 * CS ≤ Cw := (le_max_left _ _).trans hKernel
  have hCB : dirichletBlockRemainderKernelConstant S N C₁B ≤ Cw := by
    rw [dirichletBlockRemainderKernelConstant_congr (hSL.trans hS₀.symm)]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hKernel)
  have hTransposedWalks := scalar_dirichlet_transpose_walk_hasSum hM hR hme heM hD V'
    (hms.trans hmwSize) hsNorm hsInv
  refine ⟨hCount, hδSmall, walk_spacing_ratio_at_rate S hRM', hBB', hConv.1, hConv.2.1, hConv.2.2,
    ?_, ?_, ?_, hvL2, hTransposedWalks, hsUnit, hbUnit, hvUnit, hsKernelUnit⟩
  · intro p f m hm hf hs x
    have h := hsR p f hm hf hs x
    have hd := S.dF_nonneg (bc S.toDomSeq x) p.1
    have hCs : CS ≤ Cw := (le_mul_of_one_le_left hCS (by norm_num : (1 : ℝ) ≤ 48)).trans hCS48
    refine ⟨fun q hx => (h.1 q hx).trans (mul_le_mul_of_nonneg_right
      (hK _ _ _ _ _ hCs hCw hδs hd) hm), ?_⟩
    have hp := dsf0_pos S
    exact h.2.trans (mul_le_mul_of_nonneg_right
      (hK _ _ _ _ _ hCS48 hCw (by linarith only [hδs, hp]) hd) hm)
  · intro y z Z
    have h := block_data_remainder_entry_normalized S (fun f => RBlock f) hblock.2.2.2 y z Z
    have hsp : 0 ≤ (SequenceAverages.a0 S * aB S z) ^ (-4 : ℤ) := by unfold aB; positivity
    have hk := hK _ _ _ _ _ hCB hCw hδblockR (S.dF_nonneg y.1 z.1)
    refine h.trans ?_
    rw [mul_right_comm (_ / _) _ (Real.exp _), mul_right_comm (Cw / _) _ (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hsp) (norm_nonneg Z)
  · intro p J m hm hf hs i x Rt b
    have hd := S.dF_nonneg (bc S.toDomSeq x) p.1
    have hcv : CV ≤ Cw := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKernel))
    have hct : CT ≤ Cw := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKernel))
    exact ⟨(hvR p J m hf hs i x).trans (mul_le_mul_of_nonneg_right
      (hK _ _ _ _ _ hcv hCw (hδvec.trans (min_le_left _ _)) hd) hm),
      (htR p J m hf hs i x).trans (mul_le_mul_of_nonneg_right
        (hK _ _ _ _ _ hct hCw (hδvec.trans (min_le_right _ _)) hd) hm)⟩

end CoreLean.WalkLocal
