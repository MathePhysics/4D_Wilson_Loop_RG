module

public import CoreLean.WilsonLoop.Core.UncutPair
public import CoreLean.WilsonLoop.Core.StepTransportGauge

/-!
# The invariance of the potentials of the uncut walks at a pair

Core, `lem:component-weight`(iv), proof, "The invariance". Let the gauge fields `F` and `F^s` both be regular and in the axial gauge on the supports of the walks. Then `s` is
constant on the blocks (`stepCentre_eq_of_chainStep`), and the configurations of the walks and the transports at the pair with the base `F^s` are the transforms of those at the
pair with the base `F`, for every choice of the forms `𝒜` and of the transformations `w` (`exists_movedField_gauge`, `exists_cStepTransport_cutAd`). So the potentials at the
two pairs are equal (`exists_uncutPot_gauge`).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid MultiscaleAverages DomainSeq

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

omit [NeZero N] in
/-- **A gauge transformation between two fields in the axial gauge is constant on the blocks**, at a site of `Ω_n` if `Ω_{n+2} = ∅`. -/
theorem DomainSeq.stepCentre_eq_of_chainStep {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {n : ℕ} (hn : n + 1 ≤ S.k) (hΩ : D.Ω (n + 2) = ∅)
    (𝔱 : TransportRule G S) (hr : G.IsLogRadius r) {F : GField G S.size} {s : Site S.size → G.carrier} {x : Site S.size} (hx : x ∈ D.Ω n)
    (hF : ∀ l < D.toDomSeq.sc x, 𝔱.chainStep hr F l x = 1) (hF' : ∀ l < D.toDomSeq.sc x, 𝔱.chainStep hr (F.gauge s) l x = 1) : s (D.stepCentre n hn x) = s x := by
  have hk := D.toDomSeq.sc_le x
  have key : ∀ m (hm : m ≤ D.toDomSeq.sc x), s ((S.cells m (hm.trans hk)).centre ((S.cells m (hm.trans hk)).cubeOf x)) = s x := by
    intro m
    induction m with
    | zero => intro hm; rw [Scales.centre_cubeOf_zero]
    | succ m ih =>
      intro hm
      have h1 := hF' m hm
      rw [𝔱.chainStep_gauge hr F s (hm.trans hk) x, hF m hm, mul_one, mul_inv_eq_one] at h1
      exact h1.trans (ih (Nat.le_of_succ_le hm))
  by_cases h : x ∈ D.Ω (n + 1)
  · rw [stepCentre_of_mem h]
    exact key (n + 1) ((D.toDomSeq.mem_iff x (n + 1)).1 h)
  · rw [stepCentre_of_notMem h]
    exact key n ((D.toDomSeq.mem_iff x n).1 hx)

/-- **The covariance of the configurations of the walks, with the numbers of the minimiser** (`IsMovedMinimiser.movedField_cutAd`). -/
theorem MinimiserConstants.exists_movedField_gauge (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    eMc + 5 ≤ e → ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ →
    ∀ {Y : Finset (Site S.size)}, (∀ hg : eMc + (n + 1) ≤ S.mT + S.k, (S.grid (eMc + (n + 1)) hg).IsUnion Y) →
    ∀ {F F' : GField G S.size} {c C : ℝ}, 0 < c → ∀ {𝒜 𝒜' w w'}, IsMovedMinimiser D P Y n hn F c C 𝒜 w → IsMovedMinimiser D P Y n hn F' c C 𝒜' w' →
    ∀ s : Site S.size → G.carrier, (∀ x ∈ Y, s (D.stepCentre n hn x) = s x) → EqOnBondsIn Y F' (F.gauge s) →
    ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ μ x, Z μ x ∈ G.lieC) → ‖Z‖ < c * ((S.L : ℝ) ^ (n + 1))⁻¹ →
    ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → D.movedField P Y n hn F' 𝒜' w' (cutAd Y s Z) μ (x.cast D.size_eq_N0) =
      (s x : GLN) * D.movedField P Y n hn F 𝒜 w Z μ (x.cast D.size_eq_N0) * (s (x + unit _ μ) : GLN)⁻¹ := by
  intro K hK
  refine ⟨K.eM₁ + K.R₂ + 30, fun eMc heMc => ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ n hn hΩ Y hYu F F' c C hc 𝒜 𝒜' w w' h h' s hs hF Z hZ hZn μ x hx hx'
  obtain ⟨r', hr', hG', 𝔱, e', he', hle, hR, M', a, b⟩ := P
  dsimp only at hPr hPe hPt hPM hPa₀ hPa₁
  obtain rfl := hPr.symm
  obtain rfl := hPe.symm
  obtain rfl := hPM.symm
  obtain rfl := hPa₀.symm
  obtain rfl := hPa₁.symm
  change 𝔱 = TransportRule.mean S hr' hG' at hPt
  subst hPt
  subst hSL
  -- the sizes of the blocks
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hKe2 := K.two_le_eM₁
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc :=
    calc K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ K.R₂ * S.L ^ K.eM₁ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hLe : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
  have hRM' : 2 * S.L ≤ 27 * S.L ^ eMc := by omega
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  -- the localised sequence with its support
  set D' : DomainSeq S eMc he' 27 := D.boundarySeq ⟨r, hr', hG', TransportRule.mean S hr' hG', eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩ Y n hn with hD'
  have hM₁ : 0 < K.M₁ := pow_pos hLp _
  have hgr : eMc + 1 ≤ S.mT + S.k := by omega
  have hYn := hYu (by omega)
  have hYu' : (S.grid (eMc + 1) hgr).IsUnion Y := hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  let WK : D'.Support K.eM₁ heM₁ K.R₂ := localisedSeqSupport (D := D) (heMc_le := hle) (hR := hR)
    (hYu'.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu') hM₁ hMc
  have hO : MinimalOrbit hr' D' Y hG' K.a₀v K.a₁v K.B₃ :=
    hK D' ⟨rfl, by omega, hMc.trans (Nat.le_mul_of_pos_left _ (by omega)), hTen⟩ heM₁ WK
  exact IsMovedMinimiser.movedField_cutAd hRM' (WK.containsLayerBlocks hRM' hR2) (WK.containsΩOneBonds (by omega : 0 < K.R₂)) hO K.a₁v_pos.le K.a₀v_pos.le
    K.a₀v_le_regAvgSmallConst (hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))) WK.Ω_one_subset
    (Finset.subset_empty.1 ((boundarySeq_Ω_subset (n + 2)).trans_eq hΩ)) hc h h' s hs hF hZ hZn hx hx'

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The covariance of the third entry of a pair.** -/
theorem pairRemainder_gauge (S : SeqDom) (Z : Set (Site (SequenceAverages.N0 S))) (U V : Config N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) (v : Site (SequenceAverages.N0 S) → GLN) :
    pairRemainder S Z (U.gauge v) (V.gauge v) (AdF2 v K) (AdF0 v ψ) (AdF1 v p) = AdF1 v (pairRemainder S Z U V K ψ p) := by
  funext μ x
  simp only [pairRemainder, AdF1]
  rw [Ds2_gauge, Ds2_gauge, D0_gauge, D0_gauge]
  split_ifs
  · simp only [AdF1, Ad_add, Ad_sub]
  · rw [BlockAverageTransports.Ad_zero]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The locality of the third entry of a pair**: at an interior bond of `W` it reads the configurations and the forms on `W`. -/
theorem pairRemainder_congr (S : SeqDom) {W : Set (Site (SequenceAverages.N0 S))} {U U' V V' : Config N (SequenceAverages.N0 S)} {K K' : Form2 N (SequenceAverages.N0 S)}
    {ψ ψ' : Form0 N (SequenceAverages.N0 S)} {p p' : Form1 N (SequenceAverages.N0 S)} (hU : ∀ ν y, y ∈ W → y + unit _ ν ∈ W → U ν y = U' ν y)
    (hV : ∀ ν y, y ∈ W → y + unit _ ν ∈ W → V ν y = V' ν y)
    (hK : ∀ ν κ y, y ∈ W → y + unit _ ν ∈ W → y + unit _ κ ∈ W → y + unit _ ν + unit _ κ ∈ W → K ν κ y = K' ν κ y) (hψ : ∀ y ∈ W, ψ y = ψ' y)
    (hp : ∀ ν y, y ∈ W → y + unit _ ν ∈ W → p ν y = p' ν y) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S W μ x) :
    pairRemainder S Set.univ U V K ψ p μ x = pairRemainder S Set.univ U' V' K' ψ' p' μ x := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hx
  have hKK : ∀ ν, ν ≠ μ → K ν μ x = K' ν μ x ∧ K ν μ (x - unit _ ν) = K' ν μ (x - unit _ ν) := fun ν hν => by
    obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := h2 ν hν
    exact ⟨hK ν μ _ a0 a2 a1 (by rw [add_right_comm]; exact a3), hK ν μ _ b0 b2 b1 (by rw [add_right_comm]; exact b3)⟩
  have hD : ∀ {U U' : Config N (SequenceAverages.N0 S)}, (∀ ν y, y ∈ W → y + unit _ ν ∈ W → U ν y = U' ν y) →
      Ds2 (PairConcrete.aC S) U K μ x = Ds2 (PairConcrete.aC S) U' K' μ x ∧ D0 (PairConcrete.aC S) U ψ μ x = D0 (PairConcrete.aC S) U' ψ' μ x := fun hU =>
    ⟨Ds2_congr_stencil (fun ν hν => hU ν _ (h2 ν hν).2.1 (h2 ν hν).2.2.2.1) hKK, by simp only [D0, Dfw, hU μ x h0 h1, hψ x h0, hψ _ h1]⟩
  simp only [pairRemainder]
  rw [(hD hU).1, (hD hU).2, (hD hV).1, (hD hV).2, hp μ x h0 h1]

omit [CompactSpace G.carrier] in
/-- The supports of the walks grow with the sets. -/
theorem DomainSeq.walkSupport_mono {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ} (hg : e + n ≤ S.mT + S.k)
    {X X' : Set (Site (SequenceAverages.N0 D.toSeqDom))} (h : X ⊆ X') : D.walkSupport hg X ⊆ D.walkSupport hg X' := fun x hx => by
  classical
  obtain ⟨c, hc, hcx⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hx)
  obtain ⟨-, y, hy, hyc⟩ := Finset.mem_filter.1 hc
  exact mem_unionSites.2 (Cubes.mem_enlarge.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, y, h hy, hyc⟩, hcx⟩)

/-- **The invariance and the locality of the potentials of the uncut walks** (see the module documentation): `Φ`, `Ψ`, and `u` are the quadruple of the pair, the quadruples of
the walks, and the matrices of `exists_isUncut_pair`, for a base field, forms `𝒜`, transformations `w`, and the forms of the pair. The second pair is the transform of the first by
`s` on the support `Y^∼` of the domain only. -/
theorem MinimiserConstants.exists_uncutPot_gauge [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    eMc + 6 ≤ e → ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k), D.Ω (n + 2) = ∅ →
    ∀ {rM : ℝ} {f : ActNums} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD) (Sb : Set (Bd D.toSeqDom n)) {b : A.outerI Sb → ℝ}
      (_ : IsWalkFamily G (dataKind (walkSeq D.toSeqDom n mw hmw hC)) (dataKind (walkSeq D.toSeqDom n mw hmw hC))
        (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (f.outerC (walkSeq D.toSeqDom n mw hmw hC) CD) 0 (f.δI / 2 / 2)
        (A.outerω Sb) b (A.outerK Sb))
      {κc : Type*} (comp : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom)))
      (hg : e + n ≤ S.mT + S.k) {F F' : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₂ → ∀ s : Site S.size → G.carrier,
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → let W := D.walkSupport hg (A.outerω Sb ι).X
        W ⊆ D.Ω n ∧ (SupportField.restrict W F ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) ∧
          SupportField.restrict W F' ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F' l x = 1) →
    ∀ {c₁ C₂ : ℝ}, 0 < c₁ →
    ∀ {𝒜 𝒜' : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
      {w w' : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN},
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₁ C₂ (𝒜 ι) (w ι)) →
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F' c₁ C₂ (𝒜' ι) (w' ι)) →
    let Φ : GField G S.size → Form1 N (SequenceAverages.N0 D.toSeqDom) → Form2 N (SequenceAverages.N0 D.toSeqDom) → Form0 N (SequenceAverages.N0 D.toSeqDom) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun F A' K' ψ p =>
      ⟨AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • A'), K', ψ, pairRemainder D.toSeqDom Set.univ (F.toConfig.cast D.size_eq_N0)
        (AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • A')) K' ψ p⟩
    let Z : Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat := fun A' ι =>
      cutAd (D.walkSupport hg (A.outerω Sb ι).X) (1 : Site S.size → G.carrier) (D.pairForm A')
    let U : GField G S.size → (A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Config N (SequenceAverages.N0 D.toSeqDom) := fun F 𝒜 A' ι =>
      AverageHolo.moveC (D.walkField P hn hg F (A.outerω Sb ι).X) (PairConcrete.aC D.toSeqDom • 𝒜 ι (Z A' ι))
    let Ψ : GField G S.size → (A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun F 𝒜 A' ι =>
      ⟨U F 𝒜 A' ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U F 𝒜 A' ι)⟩
    let u : GField G S.size → (A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun F w A' ι x =>
      (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z A' ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z A' ι) x
    let sT : Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun x => (s (x.cast D.size_eq_N0.symm) : GLN)
    ∀ (A' B' : Form1 N (SequenceAverages.N0 D.toSeqDom)) (K' K₂ : Form2 N (SequenceAverages.N0 D.toSeqDom)) (ψ ψ₂ : Form0 N (SequenceAverages.N0 D.toSeqDom))
      (p p₂ : Form1 N (SequenceAverages.N0 D.toSeqDom)), (∀ μ x, A' μ x ∈ G.lieC) →
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ‖Z A' ι‖ < c₂ * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖Z A' ι‖ < c₁ * ((S.L : ℝ) ^ (n + 1))⁻¹) →
    ∀ (Y : Finset A.cubes.Idx) {ε η ε' η' : ℝ}, let W₀ : Finset (Site S.size) := D.walkSupport hg (A.uncutSet Sb Yc Y)
      let W : Set (Site (SequenceAverages.N0 D.toSeqDom)) := Site.cast D.size_eq_N0 '' (W₀ : Set (Site S.size))
      EqOnBondsIn W₀ F' (F.gauge s) → (∀ μ x, x ∈ W → x + unit _ μ ∈ W → B' μ x = AdF1 sT A' μ x) →
      (∀ μ ν x, x ∈ W → x + unit _ μ ∈ W → x + unit _ ν ∈ W → x + unit _ μ + unit _ ν ∈ W → K₂ μ ν x = AdF2 sT K' μ ν x) → (∀ x ∈ W, ψ₂ x = AdF0 sT ψ x) →
      (∀ μ x, x ∈ W → x + unit _ μ ∈ W → p₂ μ x = AdF1 sT p μ x) →
      A.AdmOn Y (Φ F A' K' ψ p) → A.AdmOn Y (Φ F' B' K₂ ψ₂ p₂) → A.IsUncut Sb Yc Y (Φ F A' K' ψ p) (Ψ F 𝒜 A') (u F w A') ε η →
      A.IsUncut Sb Yc Y (Φ F' B' K₂ ψ₂ p₂) (Ψ F' 𝒜' B') (u F' w' B') ε' η' →
    ∀ φ φ₂ : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat,
      (∀ c, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ A.uncutSet Sb Yc Y → φ₂ c = Ad (sT (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c)) (φ c)) →
      A.uncutPot Sb comp Yc Y (Φ F' B' K₂ ψ₂ p₂) (Ψ F' 𝒜' B') (u F' w' B') φ₂ = A.uncutPot Sb comp Yc Y (Φ F A' K' ψ p) (Ψ F 𝒜 A') (u F w A') φ := by
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  intro K hK
  obtain ⟨eMc₀, HK⟩ := MinimiserConstants.exists_movedField_gauge (N := N) hr hG L hL K hK
  obtain ⟨ct, hct, Ht⟩ := exists_cStepTransport_cutAd (N := N) hG hcx hr L
  refine ⟨eMc₀, fun eMc heMc => ⟨ct, hct, ?_⟩⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ n hn hΩ rM f mw hmw hC γ CD ΩD _ A Sb b hb κc comp Yc hg F F' α hα hαc s hY c₁ C₂ hc₁ 𝒜 𝒜' w w' hAw hAw'
    Φ Z U Ψ u sT A' B' K' K₂ ψ ψ₂ p p₂ hA' hZb Y ε η ε' η' W₀ W hFs hAs hKs hψs hps hΦ hΦ' hU hU' φ φ₂ hφ
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hsT : ∀ x, sT x ∈ G.complexified := fun x => hcx (s _).2
  have hsTc : ∀ x : Site S.size, sT (x.cast D.size_eq_N0) = (s x : GLN) := fun x => by
    change (s ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm) : GLN) = _
    rw [Site.cast_symm_cast]
  -- the supports
  have hdist : ∀ X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom)), ∀ y ∈ (S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀), ∀ z ∉ D.walkSupport hg X₀,
      S.L ^ (e + n) ≤ dinf y z := fun X₀ y hy z hz => by
    have h6 := (S.grid (e + n) hg).distGE_unionSites (r := 1) (X := D.meetingCubes hg X₀) (Y := (Cubes.enlarge (D.meetingCubes hg X₀))ᶜ)
      (fun c hc c' hc' h7 => (Finset.mem_compl.1 hc') (Cubes.mem_enlarge.2 ⟨c, hc, h7⟩)) y hy z
      (mem_unionSites.2 (Finset.mem_compl.2 fun h7 => hz (mem_unionSites.2 h7)))
    rw [one_mul] at h6
    exact h6.trans (Nat.sub_le _ _)
  have hXY : ∀ X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom)), X₀ ⊆ Site.cast D.size_eq_N0 '' ((S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀) : Set (Site S.size)) :=
    fun X₀ x' hx' => by
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
    exact ⟨x, mem_unionSites.2 (by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx', rfl⟩), rfl⟩
  have hfar : ∀ X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom)), ∀ x ∈ (S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀), ∀ y,
      dinf x y ≤ 2 * S.L ^ (n + 1) → y ∈ D.walkSupport hg X₀ := fun X₀ x hx y hy => by
    by_contra h
    have h4 := hdist X₀ x hx y h
    have h5 : 3 * S.L ^ (n + 1) ≤ S.L ^ (n + 2) := by rw [pow_succ S.L (n + 1), mul_comm]; exact Nat.mul_le_mul_left _ h3L
    have h6 : S.L ^ (n + 2) ≤ S.L ^ (e + n) := Nat.pow_le_pow_right S.L_pos (by omega)
    have h7 : 1 ≤ S.L ^ (n + 1) := pow_pos S.L_pos _
    omega
  have hWι : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → D.walkSupport hg (A.outerω Sb ι).X ⊆ W₀ := fun ι X h hX =>
    D.walkSupport_mono hg (A.subset_uncutSet h hX)
  have hFsι : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → EqOnBondsIn (D.walkSupport hg (A.outerω Sb ι).X) F' (F.gauge s) :=
    fun ι X h hX b hb => hFs b (bondsIn_mono (hWι ι X h hX) hb)
  -- the quadruple of the pair on the sets of the uncut walks
  have hF₀ : ∀ ν y, y ∈ W → y + unit _ ν ∈ W → (F'.toConfig.cast D.size_eq_N0) ν y = ((F.toConfig.cast D.size_eq_N0).gauge sT) ν y := by
    rintro ν _ ⟨y, hy, rfl⟩ hy'
    rw [← Site.cast_add_unit] at hy'
    obtain ⟨y', hy', he'⟩ := hy'
    obtain rfl := Site.cast_injective _ he'
    rw [Config.gauge, ← Site.cast_add_unit, Config.cast_apply_cast, Config.cast_apply_cast, hsTc, hsTc]
    exact congrArg Subtype.val (hFs (ν, y) (mem_bondsIn.2 ⟨hy, hy'⟩))
  have hV : ∀ ν y, y ∈ W → y + unit _ ν ∈ W → AverageHolo.moveC (F'.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • B') ν y =
      ((AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • A')).gauge sT) ν y := fun ν y hy hy' => by
    rw [← RelativeAverage.moveC_gauge]
    change expU (Complex.I • (PairConcrete.aC D.toSeqDom • B' ν y)) * _ = expU (Complex.I • Ad (sT y) (PairConcrete.aC D.toSeqDom • A' ν y)) * _
    rw [hF₀ ν y hy hy', hAs ν y hy hy', Ad_smul]
    rfl
  have hint := D.isInteriorBond_of_dinf (Y₁ := W₀) (fun y hy x hx => hfar _ y hy x (hx.trans (by
    have : 1 ≤ S.L ^ (n + 1) := pow_pos S.L_pos _
    omega))) (hXY (A.uncutSet Sb Yc Y))
  have hYW : ∀ x ∈ A.uncutSet Sb Yc Y, x ∈ W := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hXY _ hx
    exact ⟨y, hfar _ y hy y (by rw [dinf_self]; exact Nat.zero_le _), rfl⟩
  have eΦ : ((Φ F A' K' ψ p).gauge sT).EqOn (Φ F' B' K₂ ψ₂ p₂) (A.uncutSet Sb Yc Y) := by
    refine ⟨fun x hx => (hψs x (hYW x hx)).symm, fun μ x hx hx' => ⟨(hV μ x (hYW x hx) (hYW _ hx')).symm, ?_⟩, fun μ ν x h1 h2 h3 h4 =>
      (hKs μ ν x (hYW _ h1) (hYW _ h2) (hYW _ h3) (hYW _ h4)).symm⟩
    refine (congrFun (congrFun (pairRemainder_gauge D.toSeqDom Set.univ (F.toConfig.cast D.size_eq_N0) (AverageHolo.moveC (F.toConfig.cast D.size_eq_N0)
      (PairConcrete.aC D.toSeqDom • A')) K' ψ p sT) μ) x).symm.trans ?_
    exact (pairRemainder_congr D.toSeqDom hF₀ hV hKs hψs hps (hint μ x hx hx')).symm
  -- the forms of the walks
  have hZe : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → Z B' ι = cutAd (D.walkSupport hg (A.outerω Sb ι).X) s (Z A' ι) := fun ι X hdom hX => by
    funext μ z
    obtain ⟨x, rfl⟩ := Site.cast_surjective S.size_eq_nn z
    change cutAd _ (1 : Site S.size → G.carrier) (D.pairForm B') μ (x.cast S.size_eq_nn) =
      cutAd _ s (cutAd _ (1 : Site S.size → G.carrier) (D.pairForm A')) μ (x.cast S.size_eq_nn)
    by_cases hx : x ∈ D.walkSupport hg (A.outerω Sb ι).X ∧ x + unit _ μ ∈ D.walkSupport hg (A.outerω Sb ι).X
    · rw [cutAd_apply hx.1 hx.2, cutAd_apply hx.1 hx.2, cutAd_apply hx.1 hx.2, DomainSeq.pairForm, DomainSeq.pairForm, Site.cast_symm_cast,
        hAs μ _ ⟨x, hWι ι X hdom hX hx.1, rfl⟩ (by rw [← Site.cast_add_unit]; exact ⟨_, hWι ι X hdom hX hx.2, rfl⟩)]
      change Ad (1 : GLN) (PairConcrete.aC D.toSeqDom • Ad (sT (x.cast D.size_eq_N0)) (A' μ (x.cast D.size_eq_N0))) = Ad (s x : GLN) (Ad (1 : GLN) _)
      rw [Ad_one, Ad_one, hsTc, Ad_smul]
    · unfold cutAd
      rw [Site.cast_symm_cast, ite_eq_right hx, ite_eq_right hx]
  have hZl : ∀ ι ρ z, Z A' ι ρ z ∈ G.lieC := fun ι => cutAd_mem_lieC hG _ _ fun μ z => (GaugeGroup.lieCSubmodule hG).smul_mem _ (hA' μ _)
  have hWu : ∀ X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom)), (S.grid (e + n) hg).IsUnion (D.walkSupport hg X₀) := fun X₀ => isUnion_unionSites _
  have hsW : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ y ∈ D.walkSupport hg (A.outerω Sb ι).X, s (D.stepCentre n hn y) = s y :=
    fun ι X hd hX y hy => D.stepCentre_eq_of_chainStep hn hΩ P.𝔱 P.hr ((hY ι X hX).1 hy) ((hY ι X hX).2.1.2 y hy) fun l hl => by
    have h1 : l + 1 ≤ n + 1 := by
      by_contra h
      have h2 : y ∈ D.Ω (n + 2) := (D.toDomSeq.mem_iff y (n + 2)).2 (by omega)
      rw [hΩ] at h2
      exact Finset.notMem_empty _ h2
    have h2 := (hY ι X hX).2.2.2 y hy l hl
    rw [hPt] at h2 ⊢
    exact (chainStep_mean_congr P.hr P.hG (h1.trans hn) ((hWu _).of_dvd (Scales.grid_side_dvd _ _ (by omega))) (hFsι ι X hd hX) hy).symm.trans h2
  -- the transformations of the walks
  classical
  let v' : A.outerI Sb → Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun ι x =>
    if (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y ∧ ∃ X, (A.outerω Sb ι).X ⊆ Yc X then (w' ι (Z B' ι) x)⁻¹ * sT x * w ι (Z A' ι) x else 1
  have hv's : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ x, v' ι x = (w' ι (Z B' ι) x)⁻¹ * sT x * w ι (Z A' ι) x := fun ι X hd hX x => ite_eq_left ⟨hd, X, hX⟩
  have hZ' : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → (∀ ρ z, Z B' ι ρ z ∈ G.lieC) ∧ ‖Z B' ι‖ < c₁ * ((S.L : ℝ) ^ (n + 1))⁻¹ := fun ι X hd hX => by
    rw [hZe ι X hd hX]
    exact ⟨cutAd_mem_lieC hG _ s (hZl ι), (norm_cutAd_le _ s _).trans_lt (hZb ι X hX).2⟩
  have hv' : ∀ ι x, v' ι x ∈ G.complexified := fun ι x => by
    by_cases h : (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y ∧ ∃ X, (A.outerω Sb ι).X ⊆ Yc X
    · obtain ⟨hd, X, hX⟩ := h
      rw [hv's ι X hd hX]
      obtain ⟨-, -, -, h1, -⟩ := (hAw ι X hX).moved _ (hZl ι) c₁ hc₁ le_rfl (hZb ι X hX).2
      obtain ⟨-, -, -, h2, -⟩ := (hAw' ι X hX).moved _ (hZ' ι X hd hX).1 c₁ hc₁ le_rfl (hZ' ι X hd hX).2
      exact mul_mem (mul_mem (inv_mem (h2 x)) (hsT x)) (h1 x)
    · change (if _ then _ else _) ∈ _
      rw [ite_eq_right h]
      exact one_mem _
  -- the configurations of the walks on their supports
  have hcfg : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ ν y, y ∈ Site.cast D.size_eq_N0 '' (D.walkSupport hg (A.outerω Sb ι).X : Set (Site S.size)) →
      y + unit _ ν ∈ Site.cast D.size_eq_N0 '' (D.walkSupport hg (A.outerω Sb ι).X : Set (Site S.size)) →
      (U F 𝒜 A' ι).gauge (v' ι) ν y = U F' 𝒜' B' ι ν y := by
    rintro ι X hd hX ν _ ⟨x, hx, rfl⟩ hy'
    rw [← Site.cast_add_unit] at hy'
    obtain ⟨x', hx', he'⟩ := hy'
    obtain rfl := Site.cast_injective _ he'
    have h1 := HK eMc heMc hSL D P hPr hPe hPt hPM hPa₀ hPa₁ (by omega) heM₁ hn hΩ (Y := D.walkSupport hg (A.outerω Sb ι).X)
      (fun hg' => (hWu _).of_dvd (Scales.grid_side_dvd _ _ (by omega))) hc₁ (hAw ι X hX) (hAw' ι X hX) s (hsW ι X hd hX) (hFsι ι X hd hX) (Z A' ι) (hZl ι) (hZb ι X hX).2 ν x hx hx'
    rw [← hZe ι X hd hX] at h1
    change w' ι (Z B' ι) (x.cast D.size_eq_N0) * U F' 𝒜' B' ι ν (x.cast D.size_eq_N0) *
        (w' ι (Z B' ι) (x.cast D.size_eq_N0 + unit _ ν))⁻¹ =
      (s x : GLN) * (w ι (Z A' ι) (x.cast D.size_eq_N0) * U F 𝒜 A' ι ν (x.cast D.size_eq_N0) * (w ι (Z A' ι) (x.cast D.size_eq_N0 + unit _ ν))⁻¹) * (s (x + unit _ ν) : GLN)⁻¹ at h1
    change v' ι (x.cast D.size_eq_N0) * U F 𝒜 A' ι ν (x.cast D.size_eq_N0) * (v' ι (x.cast D.size_eq_N0 + unit _ ν))⁻¹ = _
    rw [hv's ι X hd hX, hv's ι X hd hX, hsTc, ← Site.cast_add_unit, hsTc, Site.cast_add_unit]
    have h2 : ∀ a b c d g h q q' : GLN, a * q' * b⁻¹ = c * (d * q * g⁻¹) * h⁻¹ → a⁻¹ * c * d * q * (b⁻¹ * h * g)⁻¹ = q' := fun a b c d g h q q' h0 => by
      have h3 : q' = a⁻¹ * (a * q' * b⁻¹) * b := by group
      rw [h3, h0]; group
    exact h2 _ _ _ _ _ _ _ _ h1
  -- the quadruples of the walks
  have eΨ : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ((Ψ F 𝒜 A' ι).gauge (v' ι)).EqOn (Ψ F' 𝒜' B' ι) (A.outerω Sb ι).X := fun ι X hd hX => by
    have hXi := D.isInteriorBond_of_dinf (Y₁ := D.walkSupport hg (A.outerω Sb ι).X) (fun y hy x hx => hfar _ y hy x (hx.trans (by
      have : 1 ≤ S.L ^ (n + 1) := pow_pos S.L_pos _
      omega))) (hXY (A.outerω Sb ι).X)
    refine ⟨fun x _ => BlockAverageTransports.Ad_zero _, fun μ x hx hx' => ⟨hcfg ι X hd hX μ x (hXi μ x hx hx').1.1 (hXi μ x hx hx').1.2, ?_⟩,
      fun μ ν x _ _ _ _ => BlockAverageTransports.Ad_zero _⟩
    refine Eq.trans ?_ (current_eq_of_interior D.toSeqDom hG (hcfg ι X hd hX) (hXi μ x hx hx'))
    exact (congrFun (congrFun (current_gauge_of_mem_lieCStabilizer (PairConcrete.aC D.toSeqDom) hG (U F 𝒜 A' ι)
      (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (hv' ι x))) μ) x).symm
  -- the matrices of the walks
  have eu : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ x ∈ (A.outerω Sb ι).X, sT x * u F w A' ι x * (v' ι x)⁻¹ = u F' w' B' ι x := fun ι X hd hX x hx => by
    obtain ⟨x, hxY, rfl⟩ := hXY _ hx
    obtain ⟨hWΩ, ⟨r1, r2⟩, r3, r4⟩ := hY ι X hX
    have hP : ∀ F : GField G S.size, SupportField.restrict (D.walkSupport hg (A.outerω Sb ι).X) F ∈ regularFields D (D.walkSupport hg (A.outerω Sb ι).X) P.hG α →
        ∀ y ν σ, plaqCorners y ν σ ⊆ D.walkSupport hg (A.outerω Sb ι).X → (plaqDev F (y, ν, σ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 := fun F hF y ν σ h => by
      have h4 := plaqDev_extend_le_of_mem_regularFields D P.hG hα.le hF F hnk (Finset.subset_inter h (h.trans hWΩ))
      rwa [SupportField.extend_restrict] at h4
    have hxW : x ∈ D.walkSupport hg (A.outerω Sb ι).X := hfar _ x hxY x (by rw [dinf_self]; exact Nat.zero_le _)
    have h1 := Ht hSL (by omega) D P hPr hPt hn hα hαc ((hWu _).of_dvd (Scales.grid_side_dvd _ _ (by omega))) (hP F r1) (hP _ r3) s (hsW ι X hd hX) (hFsι ι X hd hX) x (hfar _ x hxY)
      (fun h => r2 x hxW n ((D.toDomSeq.mem_iff x (n + 1)).1 h)) (fun h => r4 x hxW n ((D.toDomSeq.mem_iff x (n + 1)).1 h)) (Z A' ι) (hZl ι) (hZb ι X hX).1
    rw [← hZe ι X hd hX] at h1
    change sT (x.cast D.size_eq_N0) * ((D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z A' ι)) ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm))⁻¹ *
        w ι (Z A' ι) (x.cast D.size_eq_N0)) * (v' ι (x.cast D.size_eq_N0))⁻¹ =
      (D.cStepTransport n hn (AverageHolo.moveC (F'.cast S.size_eq_nn).toConfig (Z B' ι)) ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm))⁻¹ *
        w' ι (Z B' ι) (x.cast D.size_eq_N0)
    rw [Site.cast_symm_cast, h1, hv's ι X hd hX, hsTc]
    group
  -- the outer field is the transform on the sets of the uncut walks
  have hself : ∀ (Θ : Quad (walkSeq D.toSeqDom n mw hmw hC) N) X₀, Θ.EqOn Θ X₀ := fun Θ X₀ => ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have hΦv := GridMaps.admissible_of_eqOn A.loc (Quad.EqOn.symm eΦ) (hΦ'.mono A.uncutSet_subset)
  refine (A.uncutPot_congr hb (hΦ'.mono A.uncutSet_subset) (fun ι X h1 h2 => (hU' ι X h1 h2).1) (hself _ _) (fun _ _ _ _ => hself _ _) (fun _ _ _ _ _ _ => rfl) hφ).trans ?_
  exact A.uncutPot_eq_of_eqOn_gauge hb (hΦ.mono A.uncutSet_subset) (fun ι X h1 h2 => (hU ι X h1 h2).1) sT hsT hΦv v' hv'
    (fun ι X h1 h2 => GridMaps.admissible_of_eqOn A.loc (Quad.EqOn.symm (eΨ ι X h1 h2)) (hU' ι X h1 h2).1) eΦ (fun ι X h1 h2 => eΨ ι X h1 h2) (fun ι X h1 h2 => eu ι X h1 h2) φ

end WilsonLoop

end CoreLean

end
