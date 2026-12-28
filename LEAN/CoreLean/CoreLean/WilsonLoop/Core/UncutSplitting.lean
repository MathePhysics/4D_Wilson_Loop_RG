module

public import CoreLean.WilsonLoop.Core.SplittingPlaquettes
public import CoreLean.WilsonLoop.Core.UncutRebase

/-!
# The potentials of the uncut walks do not depend on the splitting

Core, `lem:component-weight`(iv). The configuration of a pair is written as `𝐔 = e^{ia₀A'}F` with a gauge field `F`. Two such splittings, also of two configurations which are
transforms of each other by a gauge transformation with values in `G`, give the same potential `ℜ(Y)` (`exists_uncutPot_splitting`): the families
`A(ζ) = A'_R + ζA'_I` and `B(ζ) = (ia₀)⁻¹ log(s e^{ia₀A(ζ)}F s⁻¹ F'⁻¹)` are two splittings for every `ζ`, they are real at the real `ζ`, and at `ζ = i` they are the given ones.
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

/-- The size of a cut off form from its size at the bonds of the set. -/
theorem norm_cutAd_pairForm_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {W : Finset (Site S.size)}
    (A' : Form1 N (SequenceAverages.N0 D.toSeqDom)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ b ∈ bondsIn W, ‖PairConcrete.aC D.toSeqDom • A' b.1 (b.2.cast D.size_eq_N0)‖ ≤ c) : ‖cutAd W (1 : Site S.size → G.carrier) (D.pairForm A')‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).2 fun μ => (pi_norm_le_iff_of_nonneg hc).2 fun z => ?_
  obtain ⟨x, rfl⟩ := Site.cast_surjective S.size_eq_nn z
  by_cases hx : x ∈ W ∧ x + unit _ μ ∈ W
  · rw [cutAd_one_pairForm D A' hx.1 hx.2]
    exact h (μ, x) (mem_bondsIn.2 hx)
  · refine le_of_eq_of_le ?_ hc
    rw [cutAd, Site.cast_symm_cast, ite_eq_right hx, norm_zero]

/-- **The potentials of the uncut walks for two splittings** (see the module documentation). -/
theorem MinimiserConstants.exists_uncutPot_splitting [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hr0 : 0 < r) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c₃ : ℝ, 0 < c₃ ∧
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
      (hg : e + n ≤ S.mT + S.k) {F F' : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c₃ → ∀ s : Site S.size → G.carrier,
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
    ∀ {n' : ℝ}, 0 < n' → n' ≤ c₃ → 21 * S.L * n' ≤ c₁ → ∀ {A' B' : Form1 N (SequenceAverages.N0 D.toSeqDom)}, (∀ μ x, A' μ x ∈ G.lieC) → (∀ μ x, B' μ x ∈ G.lieC) →
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ x ∈ Site.cast D.size_eq_N0 '' (D.walkSupport hg (A.outerω Sb ι).X : Set (Site S.size)),
        vectorBlockSpacing D.toSeqDom x * ‖fun μ => A' μ x‖ +
          vectorBlockSpacing D.toSeqDom x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC D.toSeqDom) (F.toConfig.cast D.size_eq_N0) A' q x‖ ≤ n' ∧
        vectorBlockSpacing D.toSeqDom x * ‖fun μ => B' μ x‖ ≤ n') →
    ∀ (Y : Finset A.cubes.Idx), let W₀ : Finset (Site S.size) := D.walkSupport hg (A.uncutSet Sb Yc Y)
      let W : Set (Site (SequenceAverages.N0 D.toSeqDom)) := Site.cast D.size_eq_N0 '' (W₀ : Set (Site S.size))
      (∀ ν y, y ∈ W → y + unit _ ν ∈ W → AverageHolo.moveC (F'.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • B') ν y =
        ((AverageHolo.moveC (F.toConfig.cast D.size_eq_N0) (PairConcrete.aC D.toSeqDom • A')).gauge sT) ν y) →
    ∀ (K' K₂ : Form2 N (SequenceAverages.N0 D.toSeqDom)) (ψ ψ₂ : Form0 N (SequenceAverages.N0 D.toSeqDom))
      (p p₂ : Form1 N (SequenceAverages.N0 D.toSeqDom)), VOk G (Φ F A' K' ψ p) → VOk G (Φ F' B' K₂ ψ₂ p₂) →
      A.AdmOn Y (Φ F A' K' ψ p) → A.AdmOn Y (Φ F' B' K₂ ψ₂ p₂) → GridMaps.JAgree (A.uncutSet Sb Yc Y) ((Φ F A' K' ψ p).gauge sT) (Φ F' B' K₂ ψ₂ p₂) →
    ∀ {ε η ε' η' : ℝ}, A.IsUncut Sb Yc Y (Φ F A' K' ψ p) (Ψ F 𝒜 A') (u F w A') ε η →
      A.IsUncut Sb Yc Y (Φ F' B' K₂ ψ₂ p₂) (Ψ F' 𝒜' B') (u F' w' B') ε' η' →
    ∀ φ φ₂ : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat,
      (∀ c, WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c ∈ A.uncutSet Sb Yc Y → φ₂ c = Ad (sT (WalkFamilies.cm (S := walkSeq D.toSeqDom n mw hmw hC) c)) (φ c)) →
      A.uncutPot Sb comp Yc Y (Φ F' B' K₂ ψ₂ p₂) (Ψ F' 𝒜' B') (u F' w' B') φ₂ = A.uncutPot Sb comp Yc Y (Φ F A' K' ψ p) (Ψ F 𝒜 A') (u F w A') φ := by
  intro K hK
  obtain ⟨eMc₀, HR⟩ := MinimiserConstants.exists_uncutPot_rebase (N := N) hr hG L hL K hK
  obtain ⟨m₀, hm₀, hm₀', HS⟩ := exists_splitting_path (N := N) hr hr0 hG
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨c₂, hc₂, HR⟩ := HR eMc heMc
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨min (min m₀ (1 / 12800)) (min (c₂ / 64) (min (c₂ / (6 * Real.sqrt N)) (min c₂ (1 / (512 * Real.sqrt N))))),
    lt_min (lt_min hm₀ (by norm_num)) (lt_min (by positivity) (lt_min (by positivity) (lt_min hc₂ (by positivity)))), ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ n hn hΩ rM f mw hmw hC γ CD ΩD _ A hRX Sb b hb κc comp Yc hg F F' α hα hαc s hY c₁ C₂ hc₁ 𝒜 𝒜' w w' hAw hAw'
    Φ Z U Ψ u sT n' hn' hn'c hn'1 A' B' hA'l hB'l hsz Y W₀ W hV K' K₂ ψ ψ₂ p p₂ hOk hOk' hΦ hΦ' hJ ε η ε' η' hU hU' φ φ₂ hφ
  -- the numbers
  have k1 : n' ≤ m₀ := hn'c.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : n' ≤ 1 / 12800 := hn'c.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 : 64 * n' ≤ c₂ := by
    have := hn'c.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this]
  have k4 : 6 * (Real.sqrt N * α) ≤ c₂ := by
    have h1 := hαc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have k5 : α ≤ c₂ := hαc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have k6 : Real.sqrt N * α ≤ 1 / 512 := by
    have h1 := hαc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hsα : 0 ≤ Real.sqrt N * α := mul_nonneg hsN.le hα
  have hLr : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have ha0 : PairConcrete.aC D.toSeqDom = ((S.spacing 0 : ℝ) : ℂ) := congrArg _ (a0_toSeqDom D)
  have ha0' : PairConcrete.aC D.toSeqDom ≠ 0 := by rw [ha0]; exact Complex.ofReal_ne_zero.2 (S.spacing_pos 0).ne'
  have hO : IsPreconnected (Metric.ball (0 : ℂ) 2) := (convex_ball _ _).isPreconnected
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self two_pos
  have hI : Complex.I ∈ Metric.ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num
  -- the size of the forms at a bond, in the unit of its first end
  let mb : Site S.size → ℝ := fun x => S.spacing 0 * n' / vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0)
  have hmbj : ∀ {j : ℕ} {x : Site S.size}, x ∈ D.Ω j → mb x ≤ n' * (S.spacing 0 / S.spacing j) := fun {j x} hx => by
    have h1 := spacing_le_vectorBlockSpacing D hx
    refine (div_le_div_of_nonneg_left (mul_pos (S.spacing_pos 0) hn').le (S.spacing_pos j) h1).trans_eq ?_
    ring
  have hmb0 : ∀ x, 0 ≤ mb x := fun x => (div_pos (mul_pos (S.spacing_pos 0) hn') (vectorBlockSpacing_pos _ _)).le
  have hform : ∀ (E : Form1 N (SequenceAverages.N0 D.toSeqDom)) (x : Site S.size) ρ, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖fun μ => E μ (x.cast D.size_eq_N0)‖ ≤ n' →
      ‖PairConcrete.aC D.toSeqDom • E ρ (x.cast D.size_eq_N0)‖ ≤ mb x := fun E x ρ h => by
    have h1 : ‖E ρ (x.cast D.size_eq_N0)‖ ≤ ‖fun μ => E μ (x.cast D.size_eq_N0)‖ := norm_le_pi_norm (fun μ => E μ (x.cast D.size_eq_N0)) ρ
    have h2 := (mul_le_mul_of_nonneg_left h1 (vectorBlockSpacing_pos D.toSeqDom (x.cast D.size_eq_N0)).le).trans h
    rw [ha0, norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le, le_div_iff₀ (vectorBlockSpacing_pos _ _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (S.spacing_pos 0).le
    rwa [mul_comm]
  have hfA : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X), ‖PairConcrete.aC D.toSeqDom • A' b.1 (b.2.cast D.size_eq_N0)‖ ≤ mb b.2 := fun ι X hX b hb => by
    refine hform A' b.2 b.1 (le_trans ?_ (hsz ι X hX _ ⟨b.2, (mem_bondsIn.1 hb).1, rfl⟩).1)
    exact le_add_of_nonneg_right (by positivity)
  have hfB : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X), ‖PairConcrete.aC D.toSeqDom • B' b.1 (b.2.cast D.size_eq_N0)‖ ≤ mb b.2 := fun ι X hX b hb =>
    hform B' b.2 b.1 (hsz ι X hX _ ⟨b.2, (mem_bondsIn.1 hb).1, rfl⟩).2
  have hWι : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → D.walkSupport hg (A.outerω Sb ι).X ⊆ W₀ := fun ι X h hX =>
    D.walkSupport_mono hg (A.subset_uncutSet h hX)
  have hmn : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X), mb b.2 ≤ n' * ((S.L : ℝ) ^ n)⁻¹ := fun ι X hX b hb => by
    refine (hmbj ((hY ι X hX).1 (mem_bondsIn.1 hb).1)).trans_eq ?_
    rw [S.spacing_eq_pow_mul n, div_mul_cancel_right₀ (S.spacing_pos 0).ne']
  -- the bonds of the walks with the domain `Y`
  let Pb : Fin 4 × Site S.size → Prop := fun b => ∃ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y ∧ (A.outerω Sb ι).X ⊆ Yc X ∧ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X)
  have hmain : ∀ b ∈ bondsIn W₀, expU (Complex.I • PairConcrete.aC D.toSeqDom • B' b.1 (b.2.cast D.size_eq_N0)) * (F' b.1 b.2 : GLN) =
      (s b.2 : GLN) * (expU (Complex.I • PairConcrete.aC D.toSeqDom • A' b.1 (b.2.cast D.size_eq_N0)) * (F b.1 b.2 : GLN)) * (s (b.2 + unit _ b.1) : GLN)⁻¹ := fun b hb => by
    obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
    have hsTc : ∀ x : Site S.size, sT (x.cast D.size_eq_N0) = (s x : GLN) := fun x => by
      change (s ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm) : GLN) = _
      rw [Site.cast_symm_cast]
    have h1 := hV b.1 (b.2.cast D.size_eq_N0) ⟨b.2, hb1, rfl⟩ (by rw [← Site.cast_add_unit]; exact ⟨_, hb2, rfl⟩)
    rw [Config.gauge, ← Site.cast_add_unit, hsTc, hsTc] at h1
    unfold AverageHolo.moveC at h1
    rw [Config.cast_apply_cast, Config.cast_apply_cast] at h1
    exact h1
  have hpath : ∀ b : Fin 4 × Site S.size, ∃ y : ℂ → Mat, Pb b → AnalyticOnNhd ℂ y (Metric.ball 0 2) ∧
      (∀ ζ ∈ Metric.ball (0 : ℂ) 2, y ζ ∈ G.lieC ∧ ‖y ζ‖ ≤ 20 * mb b.2 ∧ expU (Complex.I • y ζ) * (F' b.1 b.2 : GLN) =
        (s b.2 : GLN) * (expU (Complex.I • lineLie ζ (PairConcrete.aC D.toSeqDom • A' b.1 (b.2.cast D.size_eq_N0))) * (F b.1 b.2 : GLN)) * (s (b.2 + unit _ b.1) : GLN)⁻¹) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball (0 : ℂ) 2 → y t ∈ G.lie) ∧ y Complex.I = PairConcrete.aC D.toSeqDom • B' b.1 (b.2.cast D.size_eq_N0) := fun b => by
    by_cases hP : Pb b
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hP⟩
    obtain ⟨ι, X, hd, hX, hb'⟩ := hP
    have h1 := hmain b (bondsIn_mono (hWι ι X hd hX) hb')
    have hmbn : mb b.2 ≤ n' := by
      refine (hmbj (j := 0) (by rw [D.Ω_zero]; exact Finset.mem_univ _)).trans_eq ?_
      rw [div_self (S.spacing_pos 0).ne', mul_one]
    obtain ⟨y, y1, y2, y3, y4⟩ := HS (s := (s b.2 : GLN)) (g := (s b.2 : GLN) * (F b.1 b.2 : GLN) * (s (b.2 + unit _ b.1) : GLN)⁻¹ * (F' b.1 b.2 : GLN)⁻¹) (s b.2).2
      (mul_mem (mul_mem (mul_mem (s b.2).2 (F b.1 b.2).2) (inv_mem (s _).2)) (inv_mem (F' b.1 b.2).2))
      ((GaugeGroup.lieCSubmodule hG).smul_mem _ (hA'l b.1 (b.2.cast D.size_eq_N0))) ((GaugeGroup.lieCSubmodule hG).smul_mem _ (hB'l b.1 (b.2.cast D.size_eq_N0)))
      (hfA ι X hX b hb') (hfB ι X hX b hb') (hmbn.trans k1) (by
        rw [eq_mul_inv_of_mul_eq h1]
        group)
    refine ⟨y, fun _ => ⟨y1, fun ζ hζ => ⟨(y2 ζ hζ).1, (y2 ζ hζ).2.1, ?_⟩, y3, y4⟩⟩
    rw [(y2 ζ hζ).2.2]
    group
  choose y hy using hpath
  classical
  -- the two families
  let At : ℂ → Form1 N (SequenceAverages.N0 D.toSeqDom) := fun ζ μ x => lineLie ζ (A' μ x)
  let Bt : ℂ → Form1 N (SequenceAverages.N0 D.toSeqDom) := fun ζ μ x =>
    if Pb (μ, x.cast D.size_eq_N0.symm) then (PairConcrete.aC D.toSeqDom)⁻¹ • y (μ, x.cast D.size_eq_N0.symm) ζ else lineLie ζ (B' μ x)
  have hBt1 : ∀ b, Pb b → ∀ ζ, PairConcrete.aC D.toSeqDom • Bt ζ b.1 (b.2.cast D.size_eq_N0) = y b ζ := fun b hb ζ => by
    change PairConcrete.aC D.toSeqDom • (if Pb (b.1, (b.2.cast D.size_eq_N0).cast D.size_eq_N0.symm) then _ • y (b.1, (b.2.cast D.size_eq_N0).cast D.size_eq_N0.symm) ζ else _) = _
    rw [Site.cast_symm_cast, ite_eq_left hb, smul_inv_smul₀ ha0']
  have hBt0 : ∀ b, ¬Pb b → ∀ ζ, Bt ζ b.1 (b.2.cast D.size_eq_N0) = lineLie ζ (B' b.1 (b.2.cast D.size_eq_N0)) := fun b hb ζ => by
    change (if Pb (b.1, (b.2.cast D.size_eq_N0).cast D.size_eq_N0.symm) then _ else _) = _
    rw [Site.cast_symm_cast, ite_eq_right hb]
  have hBcases : ∀ (Q : (ℂ → Mat) → Prop), (∀ b, Pb b → Q fun ζ => (PairConcrete.aC D.toSeqDom)⁻¹ • y b ζ) → (∀ μ x, Q fun ζ => lineLie ζ (B' μ x)) → ∀ μ x, Q fun ζ => Bt ζ μ x := fun Q h1 h2 μ x => by
    by_cases h : Pb (μ, x.cast D.size_eq_N0.symm)
    · have e1 : (fun ζ => Bt ζ μ x) = fun ζ => (PairConcrete.aC D.toSeqDom)⁻¹ • y (μ, x.cast D.size_eq_N0.symm) ζ := funext fun ζ => ite_eq_left h
      rw [e1]; exact h1 _ h
    · have e1 : (fun ζ => Bt ζ μ x) = fun ζ => lineLie ζ (B' μ x) := funext fun ζ => ite_eq_right h
      rw [e1]; exact h2 μ x
  have hla : ∀ (E : Mat) ζ, AnalyticAt ℂ (fun ζ => lineLie ζ E) ζ := fun E ζ => analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have hain : (PairConcrete.aC D.toSeqDom)⁻¹ = (((S.spacing 0)⁻¹ : ℝ) : ℂ) := by rw [ha0, Complex.ofReal_inv]
  have eA : At Complex.I = A' := funext fun μ => funext fun x => lineLie_I _
  have eB : Bt Complex.I = B' := by
    refine funext fun μ => funext fun x => ?_
    obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    by_cases h : Pb (μ, z)
    · have h1 := (hBt1 _ h Complex.I).trans (hy _ h).2.2.2
      exact smul_right_injective _ ha0' h1
    · exact (hBt0 _ h Complex.I).trans (lineLie_I _)
  -- their sizes
  have hsA : ∀ ζ ∈ Metric.ball (0 : ℂ) 2, ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X),
      ‖PairConcrete.aC D.toSeqDom • At ζ b.1 (b.2.cast D.size_eq_N0)‖ ≤ 20 * mb b.2 := fun ζ hζ ι X hX b hb => by
    have h1 : PairConcrete.aC D.toSeqDom • At ζ b.1 (b.2.cast D.size_eq_N0) = lineLie ζ (PairConcrete.aC D.toSeqDom • A' b.1 (b.2.cast D.size_eq_N0)) := by
      rw [ha0, lineLie_smul]
    rw [h1]
    have h2 := (norm_lineLie_le (PairConcrete.aC D.toSeqDom • A' b.1 (b.2.cast D.size_eq_N0)) (mem_ball_zero_iff.1 hζ).le)
    linarith only [h2, hfA ι X hX b hb, hmb0 b.2]
  have hsB : ∀ ζ ∈ Metric.ball (0 : ℂ) 2, ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X),
      ‖PairConcrete.aC D.toSeqDom • Bt ζ b.1 (b.2.cast D.size_eq_N0)‖ ≤ 20 * mb b.2 := fun ζ hζ ι X hX b hb => by
    by_cases h : Pb b
    · rw [hBt1 b h]
      exact ((hy b h).2.1 ζ hζ).2.1
    · have h1 : PairConcrete.aC D.toSeqDom • Bt ζ b.1 (b.2.cast D.size_eq_N0) = lineLie ζ (PairConcrete.aC D.toSeqDom • B' b.1 (b.2.cast D.size_eq_N0)) := by
        rw [hBt0 b h, ha0, lineLie_smul]
      rw [h1]
      have h2 := (norm_lineLie_le (PairConcrete.aC D.toSeqDom • B' b.1 (b.2.cast D.size_eq_N0)) (mem_ball_zero_iff.1 hζ).le)
      linarith only [h2, hfB ι X hX b hb, hmb0 b.2]
  have hLn : (0 : ℝ) < ((S.L : ℝ) ^ n)⁻¹ := inv_pos.2 (pow_pos (by linarith only [hLr]) n)
  have hZs : ∀ {E : Form1 N (SequenceAverages.N0 D.toSeqDom)} {ι X}, (A.outerω Sb ι).X ⊆ Yc X → (∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X),
      ‖PairConcrete.aC D.toSeqDom • E b.1 (b.2.cast D.size_eq_N0)‖ ≤ 20 * mb b.2) → ‖Z E ι‖ < c₂ * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖Z E ι‖ < c₁ * ((S.L : ℝ) ^ (n + 1))⁻¹ := fun {E ι X} hX h => by
    have h1 : ‖Z E ι‖ ≤ 20 * n' * ((S.L : ℝ) ^ n)⁻¹ := norm_cutAd_pairForm_le D E (by positivity) fun b hb => (h b hb).trans (by linarith only [hmn ι X hX b hb])
    refine ⟨h1.trans_lt (mul_lt_mul_of_pos_right (by linarith only [k3, hn']) hLn), h1.trans_lt ?_⟩
    have h4 : 20 * n' * ((S.L : ℝ) ^ n)⁻¹ = 20 * S.L * n' * ((S.L : ℝ) ^ (n + 1))⁻¹ := by
      have : (S.L : ℝ) ≠ 0 := by linarith only [hLr]
      rw [pow_succ]; field_simp
    rw [h4]
    refine mul_lt_mul_of_pos_right ?_ (inv_pos.2 (pow_pos (by linarith only [hLr]) _))
    have h5 : 0 < S.L * n' := mul_pos (by linarith only [hLr]) hn'
    linarith only [hn'1, h5]
  -- the two splittings along the families
  have hVι : ∀ ζ ∈ Metric.ball (0 : ℂ) 2, ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X),
      expU (Complex.I • PairConcrete.aC D.toSeqDom • Bt ζ b.1 (b.2.cast D.size_eq_N0)) * (F' b.1 b.2 : GLN) =
        (s b.2 : GLN) * (expU (Complex.I • PairConcrete.aC D.toSeqDom • At ζ b.1 (b.2.cast D.size_eq_N0)) * (F b.1 b.2 : GLN)) * (s (b.2 + unit _ b.1) : GLN)⁻¹ := fun ζ hζ ι X hd hX b hb => by
    have hP : Pb b := ⟨ι, X, hd, hX, hb⟩
    have h1 : PairConcrete.aC D.toSeqDom • At ζ b.1 (b.2.cast D.size_eq_N0) = lineLie ζ (PairConcrete.aC D.toSeqDom • A' b.1 (b.2.cast D.size_eq_N0)) := by
      rw [ha0, lineLie_smul]
    rw [hBt1 b hP, h1]
    exact ((hy b hP).2.1 ζ hζ).2.2
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ Metric.ball (0 : ℂ) 2 :=
    Complex.continuous_ofReal.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by rw [Complex.ofReal_zero]; exact h0))
  -- the plaquettes on the segments
  have hpl : ∀ᶠ t : ℝ in 𝓝 0, ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ F₁ : GField G S.size,
      ((∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X), (F₁ b.1 b.2 : GLN) =
          expU (Complex.I • τ • PairConcrete.aC D.toSeqDom • At t b.1 (b.2.cast D.size_eq_N0)) * (F b.1 b.2 : GLN)) →
        SupportField.restrict (D.walkSupport hg (A.outerω Sb ι).X) F₁ ∈ plaqFields D (D.walkSupport hg (A.outerω Sb ι).X) c₂) ∧
      ((∀ b ∈ bondsIn (D.walkSupport hg (A.outerω Sb ι).X), (F₁ b.1 b.2 : GLN) =
          expU (Complex.I • τ • PairConcrete.aC D.toSeqDom • Bt t b.1 (b.2.cast D.size_eq_N0)) * (F' b.1 b.2 : GLN)) →
        SupportField.restrict (D.walkSupport hg (A.outerω Sb ι).X) F₁ ∈ plaqFields D (D.walkSupport hg (A.outerω Sb ι).X) c₂) := by
    filter_upwards [hev] with t ht ι X hd hX τ hτ F₁
    obtain ⟨-, ⟨r1, -⟩, r3, -⟩ := hY ι X hX
    have hA1 := fun x hx => (hsz ι X hX x hx).1
    have ht2 := (mem_ball_zero_iff.1 ht).le
    refine ⟨fun h => mem_plaqFields_lineLie hα r1 hn'.le hA1 k6 (by linarith only [k2]) (by linarith only [k3, k4, hsα, hn']) ht2 hτ h,
      fun h => mem_plaqFields_segment hα r1 r3 hn'.le hA1 k6 (by linarith only [k2]) ht2 s (B := fun ρ z => PairConcrete.aC D.toSeqDom • Bt t ρ (z.cast D.size_eq_N0)) (m := 20 * n')
        (by linarith only [hn']) (by linarith only [k2]) (fun j b hb hbj => (hsB t ht ι X hX b hb).trans (by linarith only [hmbj hbj])) (hVι t ht ι X hd hX) ?_ hτ h⟩
    have h1 : n' * n' ≤ 1 / 12800 * n' := mul_le_mul_of_nonneg_right k2 hn'.le
    linarith only [k3, k4, h1, hsα, hn', (by ring : (20 * n') ^ 2 = 400 * (n' * n'))]
  have hmono : ∀ {W : Finset (Site S.size)} {F : GField G S.size}, SupportField.restrict W F ∈ plaqFields D W α → SupportField.restrict W F ∈ plaqFields D W c₂ := fun h j hj p hp =>
    (h j hj p hp).trans (mul_le_mul_of_nonneg_right k5 (sq_nonneg _))
  have hfinal := HR hSL D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ hn hΩ A hRX Sb hb comp Yc hg (F := F) (F' := F') hc₂ le_rfl s
    (fun ι X hX => have h := hY ι X hX; ⟨h.1, ⟨hmono h.2.1.1, h.2.1.2⟩, hmono h.2.2.1, h.2.2.2⟩) hc₁ hAw hAw' hO h0 (At := At) (Bt := Bt)
    (fun ζ _ => analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => hla _ ζ)
    (fun ζ hζ => analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => hBcases (fun q => AnalyticAt ℂ q ζ) (fun b hb => analyticAt_const.fun_smul ((hy b hb).1 ζ hζ)) (fun μ x => hla _ ζ) μ x)
    (fun ζ hζ => ⟨fun μ x => lineLie_mem_lieC hG (hA'l μ x) ζ, hBcases (fun q => q ζ ∈ G.lieC) (fun b hb => (GaugeGroup.lieCSubmodule hG).smul_mem _ ((hy b hb).2.1 ζ hζ).1)
      fun μ x => lineLie_mem_lieC hG (hB'l μ x) ζ⟩)
    (hev.mono fun t ht => ⟨ht, fun μ x => lineLie_mem hG (hA'l μ x) t, hBcases (fun q => q t ∈ G.lie) (fun b hb => by
      beta_reduce
      rw [hain, Complex.coe_smul]
      exact (GaugeGroup.lieSubmodule hG).smul_mem _ ((hy b hb).2.2.1 t ht)) fun μ x => lineLie_mem hG (hB'l μ x) t⟩)
    (fun ζ hζ ι X hX => ⟨hZs hX (hsA ζ hζ ι X hX), hZs hX (hsB ζ hζ ι X hX)⟩) Y hVι hpl Complex.I hI
  rw [eA, eB] at hfinal
  exact hfinal hV K' K₂ ψ ψ₂ p p₂ hOk hOk' hΦ hΦ' hJ hU hU' φ φ₂ hφ

end WilsonLoop

end CoreLean

end
