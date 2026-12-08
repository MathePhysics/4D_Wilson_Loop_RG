import CoreLean.UnitFormHolo
import CoreLean.UnitLatticeIVForm
import CoreLean.UnitLatticeIVUnit

/-! # `lem:unit-form-walks`, (UF4d): the terms of one cube are covariant

For a gauge transformation `u` of `T^{(0)}` (complex, `G^c`-valued) and `ū = u(crd(·))` its restriction to `T^{(n)}`
(`levelGauge`):

* `Mⁿ(𝐔^u) = Mⁿ(𝐔)^ū` (`Mpow_gauge`, `levelGauge_eq`);
* the data and the forms on `𝖻(𝒪)` correspond covariantly: `R_{𝖻(𝒪)}(Ad_uν) = Ad_ū R_{𝖻(𝒪)}ν` and
  `liftF(Ad_ūB) = Ad_u liftF(B)`, since the gauge transformation at the layer bond carrying `b` is `ū(b₋)` (`uC_layer`);
* `Ĉ_{V^ū}(Ad_uν) = Ad_uĈ_Vν` exactly (`CmapV_gauge`), and so is `Ĉᵀ` (the pairing is `Ad`-invariant);
* `𝒢_{V^ū}(Ad_ūX)(b) = Ad_{ū(b₋)}𝒢_V(X)(b)` where the transports from the centres of the blocks containing `b` are
  good at `V` and at `V^ū` (`btil_cov`); at the pairs small on `□̃⁹` they are (`core_good`, `goodAt_small`).

Hence the three terms `h̄_□²Ĉ`, `h̄_□²Ĉᵀ` and `h̄_□²(liftF𝒢R_{𝖻(𝒪)} - 1_{𝖻(𝒪)})` satisfy (W2)(covariance). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Mⁿ(U^u) = Mⁿ(U)^ū`.** -/
lemma Vq_gauge_level [NeZero N] (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (U : Config N (nn (hS S) S.mT S.k 0))
    (u : Site (SequenceAverages.N0 S) → GLN) :
    RetainedUnit.Vq (hS S) S.mT S.k (U.gauge u) n =
      (RetainedUnit.Vq (hS S) S.mT S.k U n).gauge (levelGauge S n u) := by
  rw [levelGauge_eq S hn]
  exact SFCov.Mpow_gauge (hS S) S.mT S.k U u n hn

/-- The gauge transformation at the layer bond carrying `b ∈ 𝖻(𝒪)` is `ū(b₋)`. -/
lemma u_lbOf {S : SeqDom} {n : ℕ} (hn : n < S.k) (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN)
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ bO S n) :
    u (LayerBump.initialFine (oldSeq S n) (lbOf hn b hb)) = levelGauge S n u b.2 :=
  (uC_initialFine u (lbOf hn b hb)).symm.trans (uC_layer S n hn.le u _ b.2 b.1 rfl)

lemma u_fromBO {S : SeqDom} {n : ℕ} (hn : n < S.k) (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN)
    {c : LBond (oldSeq S n)} (hc : FromBO S n c) :
    u (LayerBump.initialFine (oldSeq S n) c) = levelGauge S n u hc.choose.2 :=
  (uC_initialFine u c).symm.trans (uC_layer S n hn.le u c hc.choose.2 hc.choose.1 hc.choose_spec.2)

/-- **`R_{𝖻(𝒪)}(Ad_uν) = Ad_ū R_{𝖻(𝒪)}ν`.** -/
lemma formOfDataL_act [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k)
    (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN) (f : LBond (oldSeq S n) → Mat) :
    formOfDataL S n (bO S n) ((dataKind (oldSeq S n)).act u f) =
      AdF (levelGauge S n u) (formOfDataL S n (bO S n) f) := by
  funext ν z
  show formOfDataL S n (bO S n) _ (ν, z).1 (ν, z).2 =
    Ad (levelGauge S n u (ν, z).2) (formOfDataL S n (bO S n) f (ν, z).1 (ν, z).2)
  by_cases hb : (ν, z) ∈ bO S n
  · rw [formOfDataL_of_mem hn subset_rfl _ hb, formOfDataL_of_mem hn subset_rfl _ hb, ← u_lbOf hn u hb]
    rfl
  · rw [formOfDataL_of_not _ hb, formOfDataL_of_not _ hb]
    simp [Ad]

/-- **`liftF(Ad_ūB) = Ad_u liftF(B)`.** -/
lemma liftFL_AdF [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k)
    (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    liftFL S n (AdF (levelGauge S n u) B) = (dataKind (oldSeq S n)).act u (liftFL S n B) := by
  funext c
  show _ = Ad (u (LayerBump.initialFine (oldSeq S n) c)) (liftFL S n B c)
  by_cases hc : FromBO S n c
  · rw [liftFL_of hc, liftFL_of hc, u_fromBO hn u hc]
    rfl
  · rw [liftFL_of_not hc, liftFL_of_not hc]
    simp [Ad]

/-- **`Ĉ` is covariant**: `Ĉ_{V^ū}(Ad_uν) = Ad_uĈ_Vν` (`CmapV_gauge`). -/
lemma chat_gauge [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k) (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN)
    (f : LBond (oldSeq S n) → Mat) :
    chat S n (V.gauge (levelGauge S n u)) ((dataKind (oldSeq S n)).act u f) =
      (dataKind (oldSeq S n)).act u (chat S n V f) := by
  rw [chat_apply, chat_apply, formOfDataL_act hn u f, CmapV_gauge S n hroom, liftFL_AdF hn u]

/-- `ntr(Z·Ad_gM) = ntr(Ad_g⁻¹Z·M)`. -/
lemma ntr_mul_Ad (g : GLN) (Z M : Mat) : ntr (Z * Ad g M) = ntr (Ad g⁻¹ Z * M) := by
  have e : Z = Ad g (Ad g⁻¹ Z) := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
  calc ntr (Z * Ad g M) = ntr (Ad g (Ad g⁻¹ Z) * Ad g M) := by rw [← e]
    _ = ntr (Ad g⁻¹ Z * M) := SFCov.ntr_Ad_Ad _ _ _

open scoped Classical in
/-- **`Ĉᵀ` is covariant**: `⟨Ĉᵀ_{V^ū}(Ad_uμ), δ_cZ⟩ = ⟨Ad_uμ, Ĉ_{V^ū}δ_cZ⟩` and `δ_cZ = Ad_u δ_c(Ad_{u_c}⁻¹Z)`. -/
lemma chatT_gauge [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k) (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (V : Config N (nn (hS S) S.mT S.k n)) (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN)
    (μ : LBond (oldSeq S n) → Mat) :
    chatT S n (V.gauge (levelGauge S n u)) ((dataKind (oldSeq S n)).act u μ) =
      (dataKind (oldSeq S n)).act u (chatT S n V μ) := by
  funext c
  have hact : ∀ (F : LBond (oldSeq S n) → Mat) c', (dataKind (oldSeq S n)).act u F c' =
      Ad (u (LayerBump.initialFine (oldSeq S n) c')) (F c') := fun _ _ => rfl
  obtain ⟨g, hg⟩ : ∃ g, g = u (LayerBump.initialFine (oldSeq S n) c) := ⟨_, rfl⟩
  refine eq_of_ntr_mul fun Z => ?_
  have hsingle : (Pi.single c Z : LBond (oldSeq S n) → Mat) =
      (dataKind (oldSeq S n)).act u (Pi.single c (Ad g⁻¹ Z)) := by
    funext c'
    rw [hact]
    by_cases h : c' = c
    · rw [h, Pi.single_eq_same, Pi.single_eq_same, ← hg, ← Ad_mul, mul_inv_cancel, Ad_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      simp [Ad]
  have hL : ntr (Z * chatT S n (V.gauge (levelGauge S n u)) ((dataKind (oldSeq S n)).act u μ) c) =
      wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) ((dataKind (oldSeq S n)).act u μ)
        (chat S n (V.gauge (levelGauge S n u)) (Pi.single c Z)) := by
    rw [← wpair_single, wpair_symm, chatT_spec]
  have hR : ntr (Ad g⁻¹ Z * chatT S n V μ c) =
      wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ (chat S n V (Pi.single c (Ad g⁻¹ Z))) := by
    rw [← wpair_single, wpair_symm, chatT_spec]
  have hZ : ntr (Z * (dataKind (oldSeq S n)).act u (chatT S n V μ) c) = ntr (Ad g⁻¹ Z * chatT S n V μ c) := by
    rw [hact, ← hg]
    exact ntr_mul_Ad g Z _
  rw [hL, hZ, hR, hsingle, chat_gauge hn hroom]
  exact SFCov.wpair_Ad _ (fun c' => u (LayerBump.initialFine (oldSeq S n) c')) μ _

open scoped Classical in
/-- **`𝒢` on the data is covariant at a bond** where the transports from the centres of the blocks of `Γ_{n+1}`
containing its bond are good at `V` and at `V^ū` (`btil_cov`; `ntr(Ad_gX Ad_gY) = ntr(XY)`; the blocks not containing
the bond contribute `0`, `Btil_zero_of_block`). -/
lemma ghat_gauge_at [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k)
    (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n) (V : Config N (nn (hS S) S.mT S.k n))
    (u : Site (SequenceAverages.N0 (oldSeq S n)) → GLN) (f : LBond (oldSeq S n) → Mat) (c : LBond (oldSeq S n))
    (hgood : ∀ hc : FromBO S n c, ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      Bm (up (hS S) S.mT S.k n y) (hS S) hc.choose.2 →
      Bm (up (hS S) S.mT S.k n y) (hS S) (hc.choose.2 + unit _ hc.choose.1) →
      GoodAt V (up (hS S) S.mT S.k n y) (hS S) ∧
        GoodAt (V.gauge (levelGauge S n u)) (up (hS S) S.mT S.k n y) (hS S)) :
    ghat S n (V.gauge (levelGauge S n u)) ((dataKind (oldSeq S n)).act u f) c =
      (dataKind (oldSeq S n)).act u (ghat S n V f) c := by
  show _ = Ad (u (LayerBump.initialFine (oldSeq S n) c)) (ghat S n V f c)
  rw [ghat_apply, ghat_apply, formOfDataL_act hn u f]
  by_cases hc : FromBO S n c
  · rw [liftFL_of hc, liftFL_of hc, u_fromBO hn u hc]
    set b := hc.choose with hbd
    set w := levelGauge S n u
    set X := formOfDataL S n (bO S n) f
    refine eq_of_ntr_mul fun Z => ?_
    set Z' := Ad (w b.2)⁻¹ Z
    have hδ : deltaB b Z = AdF w (deltaB b Z') := by
      funext ν z
      show deltaB b Z ν z = Ad (w z) (deltaB b Z' ν z)
      rw [deltaB_apply, deltaB_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        rw [← Ad_mul, mul_inv_cancel, Ad_one]
      · simp [Ad]
    rw [ntr_mul_Ad, ← pF_deltaB, ← pF_deltaB, g2op_spec, g2op_spec, hδ]
    unfold G2bil
    refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x _ => ?_
    by_cases hin : Bm (up (hS S) S.mT S.k n y) (hS S) b.2 ∧
      Bm (up (hS S) S.mT S.k n y) (hS S) (b.2 + unit _ b.1)
    · obtain ⟨hg, hg''⟩ := hgood hc y (Finset.mem_filter.1 hy).2 hin.1 hin.2
      rw [btil_cov hroom (fun _ _ _ _ => rfl) hg hg'' x, btil_cov hroom (fun _ _ _ _ => rfl) hg hg'' x,
        SFCov.ntr_Ad_Ad]
    · have hz : ∀ (V' : Config N (nn (hS S) S.mT S.k n)) (Y : Mat) (g' : Site (nn (hS S) S.mT S.k n) → GLN),
          Btil V' (up (hS S) S.mT S.k n y) (hS S) x (AdF g' (deltaB b Y)) = 0 :=
        fun V' Y g' => Btil_zero_of_block hroom V' _ x _ fun ρ z hz hz' => by
          show Ad (g' z) (deltaB b Y ρ z) = 0
          rw [deltaB_apply, if_neg]
          · simp [Ad]
          · rintro ⟨e1, e2⟩
            subst e1; subst e2
            exact hin ⟨hz, hz'⟩
      have hz1 := hz (V.gauge w) Z' w
      have hz2 := hz V Z' (fun _ => 1)
      have e1 : AdF (fun _ => (1 : GLN)) (deltaB b Z') = deltaB b Z' := by
        funext ρ z; simp [AdF]
      rw [e1] at hz2
      rw [hz1, hz2, Matrix.zero_mul, Matrix.zero_mul]
  · rw [liftFL_of_not hc, liftFL_of_not hc]
    simp [Ad]

/-- **The transports of `Mⁿ(𝐔)` from a site are good at a configuration small on `Q`** when the box of the site lies in
`Q`: on the bonds with blocks in `Q`, `Mⁿ(𝐔) = e^{iX₀}W` with `W` the `G`-extension of `Mⁿ(U_g)`, whose plaquettes are at
most `20L²α` there, and `‖X₀‖ ≤ CL²α₁` (`ulf_decomp`, `ulf_plaq`); `core_good` gives the goodness of `e^{iX₀}W` at the site,
and `goodAt_local` transfers it. The number `c` depends on `G` and `h`. -/
theorem goodAt_small [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ y : Site (nn (hS S) S.mT S.k n), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
        GoodAt (RetainedUnit.Vq (hS S) S.mT S.k U n) y (hS S) := by
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨cp, hcp, hPl⟩ := ulf_plaq G hGc hN h hh
  obtain ⟨cg, hcg, hcore⟩ := RelativeAverage.core_good (N := N) h 0
  set K : ℝ := ((2 * h + 1 : ℕ) : ℝ) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set m : ℝ := min c₁ (min cp (min (cg / 20) (cg / (C + 1)))) with hm
  have hm0 : 0 < m := lt_min hc₁ (lt_min hcp (lt_min (by positivity) (by positivity)))
  refine ⟨min (1 / 512) (m / K), lt_min (by norm_num) (by positivity), ?_⟩
  intro S hSh hlev n hn Q U0 B α α₁ hα hα₁ hsm hSW U hU y hbox
  subst hSh
  have hLK : (S.L : ℝ) ^ 2 = K := by rw [hK, L_eq S]
  have h512 : α ≤ 1 / 512 := by
    have := hsm.le.trans (min_le_left _ _); linarith
  have hKs : K * (α + α₁) < m := by
    have := hsm.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hK0] at this; linarith
  set α' : ℝ := (S.L : ℝ) ^ 2 * α with hα'd
  set α₁' : ℝ := (S.L : ℝ) ^ 2 * α₁ with hα₁'d
  have hs' : α' + α₁' = K * (α + α₁) := by rw [hα'd, hα₁'d, hLK]; ring
  have hα' : 0 ≤ α' := by positivity
  have hα₁' : 0 ≤ α₁' := by positivity
  have hsm1 : α' + α₁' < c₁ := by rw [hs']; exact hKs.trans_le (min_le_left _ _)
  have hsm2 : α' + α₁' < cp := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsm3 : α' + α₁' ≤ cg / 20 := by
    rw [hs']; exact hKs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsm4 : α' + α₁' ≤ cg / (C + 1) := by
    rw [hs']; exact hKs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Ug, hUg, hUgQ⟩ := WalkLocalTransports.smallWith_gField hSW
  have hPW := WalkLocalTransports.plaqWith_of_small G (n := n) (Nat.le_succ n) hSW hα hα₁ h512 hUgQ
  have hPg : ∀ κ x, x ∈ Q → x + unit _ κ ∈ Q → U κ x = AverageHolo.moveC Ug B κ x := fun κ x h1 h2 => by
    rw [hU κ x h1 h2]
    simp only [AverageHolo.moveC, hUgQ κ x h1 h2]
  have hblk : ∀ z ∈ DeltaP y (hS S), blockN S n z ⊆ Q := fun z hz w hw => hbox (Set.mem_biUnion hz hw)
  set W : Config N (nn (hS S) S.mT S.k n) := gExt G (RetainedUnit.Vq (hS S) S.mT S.k Ug n) with hWd
  set X0 : Form1 N (nn (hS S) S.mT S.k n) := ulfX S n Ug B with hX0d
  have hdec : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      RetainedUnit.Vq (hS S) S.mT S.k U n ν z = expU (Complex.I • X0 ν z) * W ν z ∧
      ‖X0 ν z‖ ≤ C * α₁' ∧ RetainedUnit.Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
    intro ν z h1 h2
    obtain ⟨e, hb, hV0⟩ := hDec S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm1 hPW ν z h1 h2
    have hG : RetainedUnit.Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
      rw [hV0]; exact SFBounds.VBchain_mem _ _ _ G hGc _ hUg n ν z
    have hloc : RetainedUnit.Vq (hS S) S.mT S.k U n ν z =
        RetainedUnit.Vq (hS S) S.mT S.k (AverageHolo.moveC Ug B) n ν z :=
      Vq_local_blocks S hn hlev hPg h1 h2
    refine ⟨?_, hb, hG⟩
    rw [hloc, e, hWd, gExt_eq hG]
  have hP' : ∀ μ' ν' z, LatticePaths.PlaqIn (boxR y (loD (hS S)) (hiD (hS S) 0 0)) μ' ν' z →
      hs (((plaq W μ' ν' z : GLN) : Mat) - 1) ≤ 20 * α' := by
    rintro μ' ν' z ⟨m1, m2, m3, m4⟩
    have h0 := boxR_deltaP m1
    have h1 := boxR_deltaP m2
    have h2 := boxR_deltaP m3
    have h3 := boxR_deltaP m4
    have e3 : z + unit _ ν' + unit _ μ' = z + unit _ μ' + unit _ ν' := add_right_comm _ _ _
    have g1 := (hdec μ' z (hblk _ h0) (hblk _ h1)).2.2
    have g2 := (hdec ν' (z + unit _ μ') (hblk _ h1) (hblk _ h3)).2.2
    have g3 := (hdec μ' (z + unit _ ν') (hblk _ h2) (by rw [e3]; exact hblk _ h3)).2.2
    have g4 := (hdec ν' z (hblk _ h0) (hblk _ h2)).2.2
    rw [hWd, gExt_plaq_eq _ μ' ν' z g1 g2 g3 g4]
    exact hPl S rfl n hn Q Ug hUg B α' α₁' hα' hα₁' hsm2 hPW μ' ν' z (hblk _ h0) (hblk _ h1) (hblk _ h2)
      (hblk _ h3)
  have hXb : ∀ ρ z, BoxBond y (hS S) 0 ρ z → ‖X0 ρ z‖ ≤ C * α₁' := fun ρ z hz =>
    (hdec ρ z (hblk _ (inBc_deltaP hz.1)) (hblk _ (inBc_deltaP hz.2))).2.1
  have h20 : 20 * α' ≤ cg := by
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 20)).1 (le_trans (show α' ≤ α' + α₁' by linarith) hsm3)
    linarith
  have hCa : C * α₁' ≤ cg := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < C + 1)).1 (le_trans (show α₁' ≤ α' + α₁' by linarith) hsm4)
    have e : α₁' * (C + 1) = C * α₁' + α₁' := by ring
    linarith
  have hg := (hcore W (gExt_isG G _).gauge (hlev n) y (20 * α') (C * α₁') (by positivity) (by positivity) h20 hCa
    hP' X0 hXb).1
  refine (goodAt_local (by have := hlev n; omega) fun ν z hz hz' => ?_).1 hg
  exact (hdec ν z (hblk _ (inBc_deltaP (μ := 0) (Or.inl hz))) (hblk _ (inBc_deltaP (μ := 0) (Or.inl hz')))).1.symm

/-- **(W2) covariance of `𝒞^U_□ = h̄_□²Ĉ`**, exactly (`Vq_gauge_level`, `chat_gauge`). -/
theorem termCU_cov [NeZero N] (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (Φ : Quad (walkSeq S n mw hmw hC) N) (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → GLN)
    (f : LBond (walkSeq S n mw hmw hC) → Mat) :
    (hMul (hsq hD q)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n))
        ((dataKind (walkSeq S n mw hmw hC)).act u f) =
      (dataKind (walkSeq S n mw hmw hC)).act u
        ((hMul (hsq hD q)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)) f) := by
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have e : RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n =
      (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n).gauge (levelGauge S n u) := Vq_gauge_level S hn.le Φ.U u
  have hc := chat_gauge hn hroom (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) u f
  funext c
  show ((hsq hD q c : ℝ) : ℂ) • chat S n (RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n)
      ((dataKind (oldSeq S n)).act u f) c =
    Ad (u (LayerBump.initialFine (oldSeq S n) c))
      (((hsq hD q c : ℝ) : ℂ) • chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c)
  rw [e, hc, Ad_smul]
  rfl

/-- **(W2) covariance of `𝒞^T_□ = h̄_□²Ĉᵀ`**, exactly (`Vq_gauge_level`, `chatT_gauge`). -/
theorem termCT_cov [NeZero N] (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (Φ : Quad (walkSeq S n mw hmw hC) N) (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → GLN)
    (f : LBond (walkSeq S n mw hmw hC) → Mat) :
    (hMul (hsq hD q)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n))
        ((dataKind (walkSeq S n mw hmw hC)).act u f) =
      (dataKind (walkSeq S n mw hmw hC)).act u
        ((hMul (hsq hD q)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)) f) := by
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have e : RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n =
      (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n).gauge (levelGauge S n u) := Vq_gauge_level S hn.le Φ.U u
  have hc := chatT_gauge hn hroom (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) u f
  funext c
  show ((hsq hD q c : ℝ) : ℂ) • chatT S n (RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n)
      ((dataKind (oldSeq S n)).act u f) c =
    Ad (u (LayerBump.initialFine (oldSeq S n) c))
      (((hsq hD q c : ℝ) : ℂ) • chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c)
  rw [e, hc, Ad_smul]
  rfl

open scoped Classical in
/-- **(W2) covariance of `𝒦^U_□ = h̄_□²(liftF𝒢R_{𝖻(𝒪)} - 1_{𝖻(𝒪)})`** at the pairs `Φ`, `Φ^u` small on `□̃⁹` with
`α + α₁ < c`: at a bond `c` with `h̄_□(c) ≠ 0` from `𝖻(𝒪)` the index of `□` is `n` (`index_eq_of_hW`), the boxes of the
centres of the blocks containing its bond lie in `□̃⁴` (`box_of_hW_at`), where `Mⁿ(Φ.U)` and `Mⁿ(Φ^u.U) = Mⁿ(Φ.U)^ū`
are good (`goodAt_small`); `ghat_gauge_at` applies; `1_{𝖻(𝒪)}` commutes with `Ad_u`. -/
theorem termKU_cov [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q →
      ∀ (Φ : Quad (walkSeq S n mw hmw hC) N) (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → GLN),
        Φ ∈ QSmall G c 9 q → Φ.gauge u ∈ QSmall G c 9 q → ∀ f : LBond (walkSeq S n mw hmw hC) → Mat,
        (hMul (hsq hD q)).comp (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n) - restrS S n (bO S n))
            ((dataKind (walkSeq S n mw hmw hC)).act u f) =
          (dataKind (walkSeq S n mw hmw hC)).act u
            ((hMul (hsq hD q)).comp (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n)) f) := by
  obtain ⟨c, hc, hGA⟩ := goodAt_small G hGc hN h hh
  refine ⟨c, hc, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR3 q hq Φ u hΦ hΦu f
  obtain ⟨f, rfl⟩ : ∃ f' : LBond (oldSeq S n) → Mat, f' = f := ⟨f, rfl⟩
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have e : RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n =
      (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n).gauge (levelGauge S n u) := Vq_gauge_level S hn.le Φ.U u
  funext (c0 : LBond (oldSeq S n))
  have hact : ∀ (F : LBond (oldSeq S n) → Mat) c', (dataKind (oldSeq S n)).act u F c' =
      Ad (u (LayerBump.initialFine (oldSeq S n) c')) (F c') := fun _ _ => rfl
  show ((hsq hD q c0 : ℝ) : ℂ) • (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n)
      ((dataKind (oldSeq S n)).act u f) c0 - restrS S n (bO S n) ((dataKind (oldSeq S n)).act u f) c0) =
    Ad (u (LayerBump.initialFine (oldSeq S n) c0)) (((hsq hD q c0 : ℝ) : ℂ) •
      (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c0 - restrS S n (bO S n) f c0))
  have hres : restrS S n (bO S n) ((dataKind (oldSeq S n)).act u f) c0 =
      Ad (u (LayerBump.initialFine (oldSeq S n) c0)) (restrS S n (bO S n) f c0) := by
    rw [restrS_apply, restrS_apply]
    split_ifs
    · rfl
    · simp [Ad]
  by_cases hW : hWDir _ hM hR hD q (cm c0) = 0
  · have h0 : hsq hD q c0 = 0 := by
      show hWDir _ hM hR hD q (cm c0) ^ 2 = 0
      rw [hW]; norm_num
    rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    simp [Ad]
  have hW' : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c0) ≠ 0 := hW
  have hg : ghat S n (RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n) ((dataKind (oldSeq S n)).act u f) c0 =
      Ad (u (LayerBump.initialFine (oldSeq S n) c0)) (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c0) := by
    rw [e, ghat_gauge_at hn hroom _ u f c0 ?_]
    · rfl
    intro hcB y _ hin1 hin2
    have hqn := index_eq_of_hW S hn mw hmw hC hD hR3 q hq c0 hcB hW'
    have hbox := (box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c0 hW' hcB (up (hS S) S.mT S.k n y)
      (inBc_deltaP (μ := 0) (Or.inl hin1))).trans (enl_mono' q (show 4 ≤ 9 by norm_num))
    obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB, hSW⟩ := hΦ
    obtain ⟨α', α₁', hα', hα₁', hαc', U0', B', hUB', hSW'⟩ := hΦu
    rw [hqn] at hSW hSW'
    refine ⟨hGA (walkSeq S n mw hmw hC) hSh hlev (n := n) hn.le hα hα₁ hαc hSW Φ.U hUB _ hbox, ?_⟩
    have h2 : GoodAt (RetainedUnit.Vq (hS S) S.mT S.k (Φ.gauge u).U n) (up (hS S) S.mT S.k n y) (hS S) :=
      hGA (walkSeq S n mw hmw hC) hSh hlev (n := n) hn.le hα' hα₁' hαc' hSW' (Φ.gauge u).U hUB' _ hbox
    rw [e] at h2
    exact h2
  rw [hg, hres, ← Ad_sub, Ad_smul]

end WalkFamilies
end CoreLean

end
