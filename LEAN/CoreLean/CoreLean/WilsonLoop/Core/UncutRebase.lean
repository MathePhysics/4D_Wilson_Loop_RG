module

public import CoreLean.WilsonLoop.Core.MovedRebaseMin
public import CoreLean.WilsonLoop.Core.UncutOuter
public import CoreLean.WilsonLoop.Core.ReadInner

/-!
# The potentials of the uncut walks for two representations of one pair

Core, `lem:component-weight`(iv). The potential `ℜ(Y)` of the uncut walks at a pair is formed with a representation `𝐔 = e^{ia₀A'}F` by a gauge field `F` and a form `A'`.
Here it is proved that two representations give the same value, also when the configurations are transforms of each other by a gauge transformation `s` with values in `G`
which need not be constant on the blocks. The two representations are joined by holomorphic families `A(ζ)`, `B(ζ)` which are real at real `ζ` near `0`: there the
configurations of the walks are the minimal configurations for the averages of one gauge field (`MinimiserConstants.exists_uncutPot_rebase`).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid MultiscaleAverages DomainSeq

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

theorem cutAd_one_pairForm {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {Y : Finset (Site S.size)}
    (A' : Form1 N (SequenceAverages.N0 D.toSeqDom)) {μ : Fin 4} {x : Site S.size} (hx : x ∈ Y) (hx' : x + unit _ μ ∈ Y) :
    cutAd Y (1 : Site S.size → G.carrier) (D.pairForm A') μ (x.cast S.size_eq_nn) = PairConcrete.aC D.toSeqDom • A' μ (x.cast D.size_eq_N0) := by
  rw [cutAd_apply hx hx', DomainSeq.pairForm, Site.cast_symm_cast]
  exact Ad_one _

theorem analyticAt_cutAd_pairForm {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (Y : Finset (Site S.size))
    {At : ℂ → Form1 N (SequenceAverages.N0 D.toSeqDom)} {ζ : ℂ} (h : AnalyticAt ℂ At ζ) :
    AnalyticAt ℂ (fun ζ => cutAd Y (1 : Site S.size → G.carrier) (D.pairForm (At ζ))) ζ := by
  have h1 : AnalyticAt ℂ (fun ζ => D.pairForm (At ζ)) ζ := analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun z =>
    analyticAt_const.fun_smul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h μ) _)
  exact (cutAd_analyticAt Y (1 : Site S.size → G.carrier) _).comp h1

/-- **The potentials of the uncut walks for two representations** (see the module documentation). -/
theorem MinimiserConstants.exists_uncutPot_rebase [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    eMc + 6 ≤ e → ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k), D.Ω (n + 2) = ∅ →
    ∀ {rM : ℝ} {f : ActNums} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD), 32 * S.L ≤ f.RX + 9 →
    ∀ (Sb : Set (Bd D.toSeqDom n)) {b : A.outerI Sb → ℝ}
      (_ : IsWalkFamily G (dataKind (walkSeq D.toSeqDom n mw hmw hC)) (dataKind (walkSeq D.toSeqDom n mw hmw hC))
        (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (f.outerC (walkSeq D.toSeqDom n mw hmw hC) CD) 0 (f.δI / 2 / 2)
        (A.outerω Sb) b (A.outerK Sb))
      {κc : Type*} (comp : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom)))
      (hg : e + n ≤ S.mT + S.k) {F F' : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₂ → ∀ s : Site S.size → G.carrier,
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → let W := D.walkSupport hg (A.outerω Sb ι).X
        W ⊆ D.Ω n ∧ (SupportField.restrict W F ∈ plaqFields D W α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) ∧
          SupportField.restrict W F' ∈ plaqFields D W α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F' l x = 1) →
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
    ∀ {O : Set ℂ}, IsPreconnected O → (0 : ℂ) ∈ O → ∀ {At Bt : ℂ → Form1 N (SequenceAverages.N0 D.toSeqDom)}, AnalyticOnNhd ℂ At O → AnalyticOnNhd ℂ Bt O →
      (∀ ζ ∈ O, (∀ μ x, At ζ μ x ∈ G.lieC) ∧ ∀ μ x, Bt ζ μ x ∈ G.lieC) →
      (∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ O ∧ (∀ μ x, At t μ x ∈ G.lie) ∧ ∀ μ x, Bt t μ x ∈ G.lie) →
      (∀ ζ ∈ O, ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → (‖Z (At ζ) ι‖ < c₂ * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖Z (At ζ) ι‖ < c₁ * ((S.L : ℝ) ^ (n + 1))⁻¹) ∧
        ‖Z (Bt ζ) ι‖ < c₂ * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖Z (Bt ζ) ι‖ < c₁ * ((S.L : ℝ) ^ (n + 1))⁻¹) →
    ∀ (Y : Finset A.cubes.Idx), let W₀ : Finset (Site S.size) := D.walkSupport hg (A.uncutSet Sb Yc Y)
      let W : Set (Site (SequenceAverages.N0 D.toSeqDom)) := Site.cast D.size_eq_N0 '' (W₀ : Set (Site S.size))
      -- the two representations of the configurations on the supports of the walks
      (∀ ζ ∈ O, ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X),
        expU (Complex.I • PairConcrete.aC D.toSeqDom • Bt ζ b.1 (b.2.cast D.size_eq_N0)) * (F' b.1 b.2 : GLN) =
          (s b.2 : GLN) * (expU (Complex.I • PairConcrete.aC D.toSeqDom • At ζ b.1 (b.2.cast D.size_eq_N0)) * (F b.1 b.2 : GLN)) * (s (b.2 + unit _ b.1) : GLN)⁻¹) →
      -- the plaquettes on the way to the real configurations
      (∀ᶠ t : ℝ in 𝓝 0, ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ F₁ : GField G S.size,
        ((∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X), (F₁ b.1 b.2 : GLN) =
            expU (Complex.I • τ • PairConcrete.aC D.toSeqDom • At t b.1 (b.2.cast D.size_eq_N0)) * (F b.1 b.2 : GLN)) →
          SupportField.restrict (D.walkSupport hg (A.outerω Sb ι).X) F₁ ∈ plaqFields D (D.walkSupport hg (A.outerω Sb ι).X) α) ∧
        ((∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X), (F₁ b.1 b.2 : GLN) =
            expU (Complex.I • τ • PairConcrete.aC D.toSeqDom • Bt t b.1 (b.2.cast D.size_eq_N0)) * (F' b.1 b.2 : GLN)) →
          SupportField.restrict (D.walkSupport hg (A.outerω Sb ι).X) F₁ ∈ plaqFields D (D.walkSupport hg (A.outerω Sb ι).X) α)) →
    ∀ ζ ∈ O, (∀ ν y, y ∈ W → y + unit _ ν ∈ W → AverageHolo.moveC (F'.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • Bt ζ) ν y =
        ((AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • At ζ)).gauge sT) ν y) →
    ∀ (K' K₂ : Form2 N (SequenceAverages.N0 D.toSeqDom)) (ψ ψ₂ : Form0 N (SequenceAverages.N0 D.toSeqDom))
      (p p₂ : Form1 N (SequenceAverages.N0 D.toSeqDom)), VOk G (Φ F (At ζ) K' ψ p) → VOk G (Φ F' (Bt ζ) K₂ ψ₂ p₂) →
      A.AdmOn Y (Φ F (At ζ) K' ψ p) → A.AdmOn Y (Φ F' (Bt ζ) K₂ ψ₂ p₂) → GridMaps.JAgree (A.uncutSet Sb Yc Y) ((Φ F (At ζ) K' ψ p).gauge sT) (Φ F' (Bt ζ) K₂ ψ₂ p₂) →
    ∀ {ε η ε' η' : ℝ}, A.IsUncut Sb Yc Y (Φ F (At ζ) K' ψ p) (Ψ F 𝒜 (At ζ)) (u F w (At ζ)) ε η →
      A.IsUncut Sb Yc Y (Φ F' (Bt ζ) K₂ ψ₂ p₂) (Ψ F' 𝒜' (Bt ζ)) (u F' w' (Bt ζ)) ε' η' →
    ∀ φ φ₂ : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat,
      (∀ c, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ A.uncutSet Sb Yc Y → φ₂ c = Ad (sT (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c)) (φ c)) →
      A.uncutPot Sb comp Yc Y (Φ F' (Bt ζ) K₂ ψ₂ p₂) (Ψ F' 𝒜' (Bt ζ)) (u F' w' (Bt ζ)) φ₂ = A.uncutPot Sb comp Yc Y (Φ F (At ζ) K' ψ p) (Ψ F 𝒜 (At ζ)) (u F w (At ζ)) φ := by
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  intro K hK
  obtain ⟨e₁, HK⟩ := MinimiserConstants.exists_movedField_rebase (N := N) hr hG L hL K hK
  obtain ⟨e₂, HP⟩ := MinimiserConstants.exists_hasMovedPath (N := N) hr hG L K hK
  obtain ⟨ct, hct, Ht⟩ := exists_cStepTransport_rebase (N := N) hG hcx hr L
  refine ⟨max e₁ e₂, fun eMc heMc => ?_⟩
  obtain ⟨ch, hch, HP⟩ := HP eMc ((le_max_right _ _).trans heMc)
  refine ⟨min ct ch, lt_min hct hch, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ n hn hΩ rM f mw hmw hC γ CD ΩD _ A hRX Sb b hb κc comp Yc hg F F' α hα hαc s hY c₁ C₂ hc₁ 𝒜 𝒜' w w' hAw hAw'
    Φ Z U Ψ u sT O hO h0 At Bt hAt hBt hAl hAr hZb Y W₀ W hV hpl ζ hζ hVζ K' K₂ ψ ψ₂ p p₂ hOk hOk' hΦ hΦ' hJ ε η ε' η' hU hU' φ φ₂ hφ
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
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
  have hint := D.isInteriorBond_of_dinf (Y₁ := W₀) (fun y hy x hx => hfar _ y hy x (hx.trans (by
    have : 1 ≤ S.L ^ (n + 1) := pow_pos S.L_pos _
    omega))) (hXY (A.uncutSet Sb Yc Y))
  have hYW : ∀ x ∈ A.uncutSet Sb Yc Y, x ∈ W := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hXY _ hx
    exact ⟨y, hfar _ y hy y (by rw [dinf_self]; exact Nat.zero_le _), rfl⟩
  have hWu : ∀ X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom)), (S.grid (e + n) hg).IsUnion (D.walkSupport hg X₀) := fun X₀ => isUnion_unionSites _
  -- the forms of the walks
  have hZl : ∀ ζ ∈ O, ∀ ι, (∀ ρ z, Z (At ζ) ι ρ z ∈ G.lieC) ∧ ∀ ρ z, Z (Bt ζ) ι ρ z ∈ G.lieC := fun ζ hζ ι =>
    ⟨cutAd_mem_lieC hG _ _ fun μ z => (GaugeGroup.lieCSubmodule hG).smul_mem _ ((hAl ζ hζ).1 μ _), cutAd_mem_lieC hG _ _ fun μ z => (GaugeGroup.lieCSubmodule hG).smul_mem _ ((hAl ζ hζ).2 μ _)⟩
  have hreal : ∀ {E : Form1 N (SequenceAverages.N0 D.toSeqDom)}, (∀ μ x, E μ x ∈ G.lie) → ∀ ι ρ z, Z E ι ρ z ∈ G.lie := fun {E} hE ι =>
    cutAd_mem_lie _ _ fun μ z => by
      change ((SequenceAverages.a0 D.toSeqDom : ℝ) : ℂ) • E μ _ ∈ G.lie
      rw [Complex.coe_smul]
      exact (GaugeGroup.lieSubmodule hG).smul_mem _ (hE μ _)
  have hsame : ∀ ζ ∈ O, ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → SameMoved (D.walkSupport hg (A.outerω Sb ι).X) s F F' (Z (At ζ) ι) (Z (Bt ζ) ι) := fun ζ hζ ι X hd hX b hb => by
    obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
    have e1 : Z (Bt ζ) ι b.1 (b.2.cast S.size_eq_nn) = _ := cutAd_one_pairForm D (Bt ζ) hb1 hb2
    have e2 : Z (At ζ) ι b.1 (b.2.cast S.size_eq_nn) = _ := cutAd_one_pairForm D (At ζ) hb1 hb2
    rw [e1, e2]
    exact hV ζ hζ ι X hd hX b hb
  have hval : ∀ {E : Form1 N (SequenceAverages.N0 D.toSeqDom)} {F F₁ : GField G S.size} {ι} {τ : ℝ}, (F₁.cast S.size_eq_nn).toConfig = AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (τ • Z E ι) →
      ∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X), (F₁ b.1 b.2 : GLN) =
        expU (Complex.I • τ • PairConcrete.aC D.toSeqDom • E b.1 (b.2.cast D.size_eq_N0)) * (F b.1 b.2 : GLN) := fun {E F F₁ ι τ} h b hb => by
    obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
    have h1 := congrFun (congrFun h b.1) (b.2.cast S.size_eq_nn)
    rw [GField.toConfig_cast, GField.toConfig_cast, Config.cast_apply_cast] at h1
    unfold AverageHolo.moveC at h1
    have e1 : Z E ι b.1 (b.2.cast S.size_eq_nn) = _ := cutAd_one_pairForm D E hb1 hb2
    rw [Config.cast_apply_cast, Pi.smul_apply, Pi.smul_apply, e1] at h1
    exact h1
  -- the configurations of the walks on their supports
  let sc : Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun x => (s (D.stepCentre n hn (x.cast D.size_eq_N0.symm)) : GLN)
  have hscc : ∀ x : Site S.size, sc (x.cast D.size_eq_N0) = (s (D.stepCentre n hn x) : GLN) := fun x => by
    change (s (D.stepCentre n hn ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm)) : GLN) = _
    rw [Site.cast_symm_cast]
  classical
  let v' : A.outerI Sb → Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun ι x =>
    if (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y ∧ ∃ X, (A.outerω Sb ι).X ⊆ Yc X then (w' ι (Z (Bt ζ) ι) x)⁻¹ * sc x * w ι (Z (At ζ) ι) x else 1
  have hv's : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ x, v' ι x = (w' ι (Z (Bt ζ) ι) x)⁻¹ * sc x * w ι (Z (At ζ) ι) x :=
    fun ι X hd hX x => ite_eq_left ⟨hd, X, hX⟩
  have hv' : ∀ ι x, v' ι x ∈ G.complexified := fun ι x => by
    by_cases h : (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y ∧ ∃ X, (A.outerω Sb ι).X ⊆ Yc X
    · obtain ⟨hd, X, hX⟩ := h
      rw [hv's ι X hd hX]
      obtain ⟨-, -, -, h1, -⟩ := (hAw ι X hX).moved _ (hZl ζ hζ ι).1 c₁ hc₁ le_rfl (hZb ζ hζ ι X hX).1.2
      obtain ⟨-, -, -, h2, -⟩ := (hAw' ι X hX).moved _ (hZl ζ hζ ι).2 c₁ hc₁ le_rfl (hZb ζ hζ ι X hX).2.2
      exact mul_mem (mul_mem (inv_mem (h2 x)) (hcx (s _).2)) (h1 x)
    · change (if _ then _ else _) ∈ _
      rw [ite_eq_right h]
      exact one_mem _
  have hcfg : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ ν y, y ∈ Site.cast D.size_eq_N0 '' (D.walkSupport hg (A.outerω Sb ι).X : Set (Site S.size)) →
      y + unit _ ν ∈ Site.cast D.size_eq_N0 '' (D.walkSupport hg (A.outerω Sb ι).X : Set (Site S.size)) →
      (U F 𝒜 (At ζ) ι).gauge (v' ι) ν y = U F' 𝒜' (Bt ζ) ι ν y := by
    rintro ι X hd hX ν _ ⟨x, hx, rfl⟩ hy'
    rw [← Site.cast_add_unit] at hy'
    obtain ⟨x', hx', he'⟩ := hy'
    obtain rfl := Site.cast_injective _ he'
    have hYu : ∀ hg' : eMc + (n + 1) ≤ S.mT + S.k, (S.grid (eMc + (n + 1)) hg').IsUnion (D.walkSupport hg (A.outerω Sb ι).X) := fun hg' =>
      (hWu _).of_dvd (Scales.grid_side_dvd _ _ (by omega))
    have h1 := HK eMc ((le_max_left _ _).trans heMc) hSL D P hPr hPe hPt hPM hPa₀ hPa₁ (by omega) heM₁ hn hΩ (Y := D.walkSupport hg (A.outerω Sb ι).X)
      hYu hc₁ (hAw ι X hX) (hAw' ι X hX) s hO h0 (Z := fun ζ => Z (At ζ) ι) (Z' := fun ζ => Z (Bt ζ) ι)
      (fun ζ hζ => analyticAt_cutAd_pairForm D _ (hAt ζ hζ)) (fun ζ hζ => analyticAt_cutAd_pairForm D _ (hBt ζ hζ))
      (fun ζ hζ => ⟨(hZl ζ hζ ι).1, (hZb ζ hζ ι X hX).1.2⟩) (fun ζ hζ => ⟨(hZl ζ hζ ι).2, (hZb ζ hζ ι X hX).2.2⟩) (by
        filter_upwards [hAr, hpl] with t ⟨ht, h2, h3⟩ h4
        exact ⟨ht, hreal h2 ι, hreal h3 ι, hsame t ht ι X hd hX,
          HP hSL D P hPr hPe hPt hPM hPa₀ hPa₁ (by omega) heM₁ hn hΩ hYu (hY ι X hX).1 hα (hαc.trans (min_le_right _ _)) fun τ hτ F₁ hF₁ => (h4 ι X hd hX τ hτ F₁).1 (hval hF₁),
          HP hSL D P hPr hPe hPt hPM hPa₀ hPa₁ (by omega) heM₁ hn hΩ hYu (hY ι X hX).1 hα (hαc.trans (min_le_right _ _)) fun τ hτ F₁ hF₁ => (h4 ι X hd hX τ hτ F₁).2 (hval hF₁)⟩)
      ζ hζ ν x (mem_bondsIn.2 ⟨hx, hx'⟩)
    change w' ι (Z (Bt ζ) ι) (x.cast D.size_eq_N0) * U F' 𝒜' (Bt ζ) ι ν (x.cast D.size_eq_N0) *
        (w' ι (Z (Bt ζ) ι) (x.cast D.size_eq_N0 + unit _ ν))⁻¹ =
      (s (D.stepCentre n hn x) : GLN) * (w ι (Z (At ζ) ι) (x.cast D.size_eq_N0) * U F 𝒜 (At ζ) ι ν (x.cast D.size_eq_N0) * (w ι (Z (At ζ) ι) (x.cast D.size_eq_N0 + unit _ ν))⁻¹) *
        (s (D.stepCentre n hn (x + unit _ ν)) : GLN)⁻¹ at h1
    change v' ι (x.cast D.size_eq_N0) * U F 𝒜 (At ζ) ι ν (x.cast D.size_eq_N0) * (v' ι (x.cast D.size_eq_N0 + unit _ ν))⁻¹ = _
    rw [hv's ι X hd hX, hv's ι X hd hX, hscc, ← Site.cast_add_unit, hscc, Site.cast_add_unit]
    have h2 : ∀ a b c d g h q q' : GLN, a * q' * b⁻¹ = c * (d * q * g⁻¹) * h⁻¹ → a⁻¹ * c * d * q * (b⁻¹ * h * g)⁻¹ = q' := fun a b c d g h q q' h0 => by
      have h3 : q' = a⁻¹ * (a * q' * b⁻¹) * b := by group
      rw [h3, h0]; group
    exact h2 _ _ _ _ _ _ _ _ h1
  -- the quadruples of the walks
  have eΨ : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ((Ψ F 𝒜 (At ζ) ι).gauge (v' ι)).EqOn (Ψ F' 𝒜' (Bt ζ) ι) (A.outerω Sb ι).X := fun ι X hd hX => by
    have hXi := D.isInteriorBond_of_dinf (Y₁ := D.walkSupport hg (A.outerω Sb ι).X) (fun y hy x hx => hfar _ y hy x (hx.trans (by
      have : 1 ≤ S.L ^ (n + 1) := pow_pos S.L_pos _
      omega))) (hXY (A.outerω Sb ι).X)
    refine ⟨fun x _ => BlockAverageTransports.Ad_zero _, fun μ x hx hx' => ⟨hcfg ι X hd hX μ x (hXi μ x hx hx').1.1 (hXi μ x hx hx').1.2, ?_⟩,
      fun μ ν x _ _ _ _ => BlockAverageTransports.Ad_zero _⟩
    refine Eq.trans ?_ (current_eq_of_interior D.toSeqDom hG (hcfg ι X hd hX) (hXi μ x hx hx'))
    exact (congrFun (congrFun (current_gauge_of_mem_lieCStabilizer (PairConcrete.aC D.toSeqDom) hG (U F 𝒜 (At ζ) ι)
      (fun x => GaugeGroup.complexified_le_lieCStabilizer hG (hv' ι x))) μ) x).symm
  -- the matrices of the walks at the outer bonds
  have eu : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ c ∈ A.outerSet Sb, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ (A.outerω Sb ι).X →
      sT (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c) * u F w (At ζ) ι (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c) *
        (v' ι (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c))⁻¹ = u F' w' (Bt ζ) ι (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c) := fun ι X hd hX c hc hcX => by
    obtain ⟨b₀, -, hb₀⟩ := hc
    have hcm := cm_of_key (S := D.toSeqDom) (mw := mw) (hmw := hmw) (hC := hC) (b := b₀) (c := c) hn hb₀
    obtain ⟨x, hxY, hxc⟩ := hXY _ hcX
    rw [← hxc]
    obtain ⟨hWΩ, ⟨r1, r2⟩, r3, r4⟩ := hY ι X hX
    have hcentre : (S.cells n hnk).centre ((S.cells n hnk).cubeOf x) = x := by
      have h5 : S.emb x ∈ D.toSeqDom.TL n := by
        have h6 : D.toSeqDom.ef (x.cast D.size_eq_N0) = RetainedGauge.levelPoint D.toSeqDom n b₀.2 := by
          rw [hxc, hcm]
          exact RetainedGauge.levelPoint_ups D.toSeqDom hnk b₀.2
        have h7 : D.toSeqDom.ef (x.cast D.size_eq_N0) = S.emb x := by rw [DomainSeq.ef_eq_emb, Site.cast_cast, Site.cast_rfl]
        rw [← h7, h6]
        exact RetainedGauge.levelPoint_mem_lattice D.toSeqDom hnk _
      exact CubeGrid.centre_cubeOf_eq_self_iff.2 (Scales.emb_mem_T_iff.1 h5)
    have hP : ∀ {F : GField G S.size}, SupportField.restrict (D.walkSupport hg (A.outerω Sb ι).X) F ∈ plaqFields D (D.walkSupport hg (A.outerω Sb ι).X) α →
        ∀ y ν σ, plaqCorners y ν σ ⊆ D.walkSupport hg (A.outerω Sb ι).X → (plaqDev F (y, ν, σ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 := fun {F} hF y ν σ h => by
      have h4 := plaqDev_extend_le_of_mem_plaqFields D hα.le hF F hnk (Finset.subset_inter h (h.trans hWΩ))
      rwa [SupportField.extend_restrict] at h4
    have hxW : x ∈ D.walkSupport hg (A.outerω Sb ι).X := hfar _ x hxY x (by rw [dinf_self]; exact Nat.zero_le _)
    have hsn : (0 : ℝ) ≤ (S.spacing 0 / S.spacing n) ^ 2 := sq_nonneg _
    have h1 := Ht hSL (by omega) D P hPr hPt hn hα (hαc.trans (min_le_left _ _)) ((hWu _).of_dvd (Scales.grid_side_dvd _ _ (by omega))) (hP r1) (hP r3) s x hcentre (hfar _ x hxY)
      (fun h => r2 x hxW n ((D.toDomSeq.mem_iff x (n + 1)).1 h)) (fun h => r4 x hxW n ((D.toDomSeq.mem_iff x (n + 1)).1 h)) hO h0
      (Z := fun ζ => Z (At ζ) ι) (Z' := fun ζ => Z (Bt ζ) ι)
      (fun ζ hζ => analyticAt_cutAd_pairForm D _ (hAt ζ hζ)) (fun ζ hζ => analyticAt_cutAd_pairForm D _ (hBt ζ hζ))
      (fun ζ hζ => ⟨(hZl ζ hζ ι).1, (hZb ζ hζ ι X hX).1.1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _)))⟩)
      (fun ζ hζ => ⟨(hZl ζ hζ ι).2, (hZb ζ hζ ι X hX).2.1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _)))⟩) (by
        filter_upwards [hAr, hpl] with t ⟨ht, h2, h3⟩ h4
        refine ⟨hreal h2 ι, hreal h3 ι, hsame t ht ι X hd hX, fun F₁ hF₁ y ν σ h => ?_⟩
        refine (hP ((h4 ι X hd hX 1 (right_mem_Icc.2 zero_le_one) F₁).1 (hval (by rw [one_smul]; exact hF₁))) y ν σ h).trans (mul_le_mul_of_nonneg_right ?_ hsn)
        linarith only [hα]) ζ hζ
    change sT (x.cast D.size_eq_N0) * ((D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z (At ζ) ι)) ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm))⁻¹ *
        w ι (Z (At ζ) ι) (x.cast D.size_eq_N0)) * (v' ι (x.cast D.size_eq_N0))⁻¹ =
      (D.cStepTransport n hn (AverageHolo.moveC (F'.cast S.size_eq_nn).toConfig (Z (Bt ζ) ι)) ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm))⁻¹ *
        w' ι (Z (Bt ζ) ι) (x.cast D.size_eq_N0)
    rw [Site.cast_symm_cast, h1, hv's ι X hd hX, hsTc, hscc]
    group
  exact A.uncutPot_eq_of_transform hb hRX hcx (fun x => (s _).2) hOk hOk' hΦ hΦ' hint hVζ hJ (fun ι X h1 h2 => (hU ι X h1 h2).1) (fun ι X h1 h2 => (hU' ι X h1 h2).1)
    v' hv' eΨ eu hφ

end WilsonLoop

end CoreLean

end
