module

public import CoreLean.P3B30b
public import CoreLean.LP3f

@[expose] public section

/-! # `lem:domain-pair`(iii): the chains of `Y^{∼−2}` when `Y` lies in one layer

BALABAN_CORE.tex (`959793639893`), `lem:domain-pair`(iii): "Let a sequence of domains `{Ω_i}` as in Corollary
`cor:minimiser-regular` be given, with `Y ⊂ Ω_{n+1}` and `Y ∩ Ω_{n+2} = ∅`, and let `𝐔 = U` be the restriction to `Y` of
a gauge field in its set `𝔘(a^v₀)` which is critical for it and in the axial gauge. Then `𝐔^Y = U` on the bonds of
`Y^{∼−2}`, and `T(x) = id` at the sites of `T^{(n)}` in `Y^{∼−2}`."

The proof of `lem:layer-pair`(iii) (LP3d, LP3f, LP3g) uses the hypothesis `Ω_{n+2} = ∅` of the sequence of
`def:layer-pair` at one point only: at a point of `Y^{∼−1} ⊂ Y` the domains `Ω_i`, `i ⩾ n + 2`, are excluded; for this
`Y ∩ Ω_{n+2} = ∅` suffices. The lemmata of LP3d and LP3f and the statement of LP3g are here with this hypothesis
(the suffix `_Y`), with the same proofs otherwise.
* `layer_iff_of_tildeNeg_Y`, `block_of_tildeNeg_two_Y`, `restrict_agrees_of_tildeNeg_two_Y`,
  `blockChainTransport_restrict_one_Y`, `gauge_one_of_tildeNeg_two_Y`, `layerPair_iii_Y`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- At a point of `Y^{∼−1}` the domains of `𝖲_Y` are those of the given sequence. -/
theorem layer_iff_of_tildeNeg_Y {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S)
    (hn : n < S.k) (Y : Set (Tor (ellT S.L S.mT))) (hY2 : Y ∩ S.Ω (n + 2) = ∅) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y) (i : ℕ) :
    y ∈ localisedDomain S Q.P.m₁ Q.mc (n + 1) Y i ↔ y ∈ S.Ω i := by
  constructor
  · exact fun h => localisedDomain_subset S Q.P.m₁ Q.mc (n + 1) Y i h
  · intro h
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; unfold localisedDomain; simp only [ite_true]; exact mem_univ _
    · by_cases hi : i ≤ n + 1
      · exact localised_layer_of_tildeNeg S hn Q.m₁_le hmc hM hy hpos hi h
      · exfalso
        have h2 : S.Ω i ⊆ S.Ω (n + 2) := S.Ω_anti (by omega)
        have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
        have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
        have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
        have hyY : y ∈ Y := tildeNeg_subset S hs hMpos hp Y hy
        have : y ∈ Y ∩ S.Ω (n + 2) := ⟨hyY, h2 h⟩
        rw [hY2] at this
        exact this

/-- **The block of a site of `Y^{∼−2}`** (see the module documentation). -/
theorem block_of_tildeNeg_two_Y {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S)
    (hn : n < S.k) (Y : Set (Tor (ellT S.L S.mT))) (hY2 : Y ∩ S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R)
    (hmc : Q.mc ≤ S.mM) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
      (determiningBlockOfFine TY x).val.1 ≤ n + 1 ∧
      (∀ z, z ∈ S.Δy (determiningBlockOfFine TY x).val → z ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y) ∧
      (determiningBlockOfFine TY x).val ∈ S.detSet := by
  intro SY TY x hx
  set s := gridSide S (S.L ^ S.mM) n with hsdef
  have hs : 0 < s := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  set p := determiningBlockOfFine TY x with hpdef
  have hxp : S.ef x ∈ S.Δy p.val := mem_determiningBlockOfFine TY x
  have hyΓ : p.val.2 ∈ TY.Γ p.val.1 := p.property.2
  have hyΩ : p.val.2 ∈ localisedDomain S Q.P.m₁ Q.mc (n + 1) Y p.val.1 := hyΓ.1.1
  -- the layer of `y` is at most `n + 1`
  have hjn : p.val.1 ≤ n + 1 := by
    by_contra hj
    rw [localisedDomain_empty S Q.P.m₁ Q.mc (n + 1) Y (by omega : n + 1 < p.val.1)] at hyΩ
    exact hyΩ
  -- `a_j ≤ s/2`
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have heta : 0 < eta S.L S.k := by
    have := Lattices.sp_pos (k := S.k) S.Lpos 0
    simpa [Lattices.sp] using this
  have hLM : (2 * S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : 1 ≤ S.L ^ Q.mc := Nat.one_le_pow _ _ S.Lpos
    have h2 : 2 * S.L ≤ S.L ^ S.mM := by nlinarith
    exact_mod_cast h2
  have hsp : sp S.L S.k p.val.1 ≤ s / 2 := by
    have h1 : sp S.L S.k p.val.1 ≤ sp S.L S.k (n + 1) := by
      simp only [Lattices.sp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hjn) heta.le
    have h2 : sp S.L S.k (n + 1) = S.L * sp S.L S.k n := by simp only [Lattices.sp, pow_succ]; ring
    have h3 : s = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := rfl
    have h4 : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
    rw [h3]
    nlinarith
  have hdx : dist (S.ef x) p.val.2 ≤ sp S.L S.k p.val.1 / 2 := S.mem_Δ_dist hxp
  have hsp0 : 0 < sp S.L S.k p.val.1 := Lattices.sp_pos S.Lpos _
  -- the point and the block lie in `Y^{∼−1}`
  have hy1 : p.val.2 ∈ tildeNeg S s 1 Y := by
    refine near_tildeNeg_two S hs hMpos hp hx ?_
    exact le_trans (le_of_eq (dist_comm _ _)) (by linarith only [hdx, hsp, hsp0])
  refine ⟨hjn, fun z hz => ?_, ?_⟩
  · refine near_tildeNeg_two S hs hMpos hp hx ?_
    have hdz : dist z p.val.2 ≤ sp S.L S.k p.val.1 / 2 := S.mem_Δ_dist hz
    have h1 := dist_triangle z p.val.2 (S.ef x)
    have h2 := dist_comm (S.ef x) p.val.2
    linarith only [h1, h2, hdz, hdx, hsp]
  · refine ⟨p.property.1, ⟨localisedDomain_subset S Q.P.m₁ Q.mc (n + 1) Y _ hyΩ, hyΓ.1.2⟩, fun h => ?_⟩
    exact hyΓ.2 ((layer_iff_of_tildeNeg_Y S n Q hn Y hY2 hmc hM hy1 (p.val.1 + 1)).2 h)

section Setting

variable {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S)
  (hn : n < S.k) (Y : Set (Tor (ellT S.L S.mT))) (hY2 : Y ∩ S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R)
  (hmc : Q.mc ≤ S.mM) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)

include hY2 hM

/-- The block of a site of `Y^{∼−2}`, as a determining point of the given sequence, on whose bonds `U'|_Y` agrees with
`U'`. -/
theorem restrict_agrees_of_tildeNeg_two_Y (U' : Cfg[S]) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    ∀ x : Fine[S], S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
      ∃ hdet : (determiningBlockOfFine TY x).val ∈ S.detSet,
        AgreesOnDeterminingBlock S ⟨(determiningBlockOfFine TY x).val, hdet⟩ 0
          (supportedConfigValue TY Yf (restrictSupport TY Yf U')) U' := by
  intro SY TY Yf x hx
  obtain ⟨-, hblk, hdet⟩ := block_of_tildeNeg_two_Y S n Q hn Y hY2 h27 hmc hM x hx
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hsub := tildeNeg_subset S hs hMpos hp Y
  refine ⟨hdet, fun μ z hz hz' => ?_⟩
  exact support_config_value_on TY Yf U' μ z ⟨hsub (hblk _ hz), hsub (hblk _ hz')⟩

/-- **`W(y, x) = id` for `U'|_Y` at the sites of `Y^{∼−2}`.** -/
theorem blockChainTransport_restrict_one_Y (U' : Cfg[S]) (hAx : IsAxialGauge S U') :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    ∀ x : Fine[S], S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
      blockChainTransport TY (supportedConfigValue TY Yf (restrictSupport TY Yf U')) x = 1 := by
  intro SY TY Yf x hx
  obtain ⟨hdet, hAg⟩ := restrict_agrees_of_tildeNeg_two_Y S n Q hn Y hY2 h27 hmc hM U' x hx
  set p := determiningBlockOfFine TY x with hpdef
  let p' : BPt S := ⟨p.val, hdet⟩
  have hx0 : levelPoint TY 0 x ∈ TY.Δy p.val := mem_determiningBlockOfFine TY x
  have hAg' : AgreesOnDeterminingBlock TY p 0 (supportedConfigValue TY Yf (restrictSupport TY Yf U')) U' := hAg
  exact chainTransport_one_of_blockAxial TY _ U' p (fun j hj z hz y => hAx p' j hj z hz y) hAg' x hx0
    p.val.1 (by rw [Nat.zero_add])

/-- **`u = id` at the sites of `Y^{∼−2}`.** -/
theorem gauge_one_of_tildeNeg_two_Y (U' : Cfg[S]) (hAx : IsAxialGauge S U') :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    let F := supportedConfigValue TY Yf (restrictSupport TY Yf U')
    AxialTransportData G TY .mean F → ∀ u : Fine[TY] → GLN, (∀ x, u x ∈ G.carrier) → FixesDetermining TY u →
      IsAxialGauge TY (F.gauge u) →
    ∀ x : Fine[S], S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y → u x = 1 := by
  intro SY TY Yf F hF u hu hfix hAxu x hx
  obtain ⟨hdet, hAg⟩ := restrict_agrees_of_tildeNeg_two_Y S n Q hn Y hY2 h27 hmc hM U' x hx
  set p := determiningBlockOfFine TY x with hpdef
  let p' : BPt S := ⟨p.val, hdet⟩
  have hSize : ∀ j < p'.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := fun j hj =>
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p'.property.1))
  refine gauge_one_on_block_fine TY F hF u hu hfix p (fun j hj z hz y => ?_) (fun j hj z hz y => hAxu p j hj z hz y)
    x (mem_determiningBlockOfFine TY x)
  have h := averaged_transport_congr_on_determining_block S .mean p' hSize hAg hj z hz y
  exact h.trans (hAx p' j hj z hz y)

end Setting

/-- **`lem:layer-pair`(iii)** (see the module documentation). -/
theorem layerPair_iii_Y (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ cdl : ℝ, cdl ≤ c₃ →
  ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    (hn : n < S.k) →
    (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
  ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y → Y ∩ S.Ω (n + 2) = ∅ →
  let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
  let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
  let Yf := SeqDom.ef TY ⁻¹' Y
  let Ym2 := SeqDom.ef TY ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y
  ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
  ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
    (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ α₁) →
    (∀ U' : Config N (SequenceAverages.N0 S), RetainedGauge.RegularField S hG U' Q.P.aV0 →
      CriticalField S hG U' → IsAxialGauge S U' → U = restrictSupport TY Yf U' → (∀ b, A' b = 0) →
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
        (∀ μ x, x ∈ bondsOf Ym2 μ → d.critical μ x = U' μ x) ∧ ∀ x ∈ Ym2, d.transport x = 1) := by
  classical
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cdl₁, K, hcdl₁, hK, hCE⟩ := layerPair_chart_exists G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cax, hcax, hAxC⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, haV0, -, hB₃, -⟩ := hP₀'
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  set D : ℝ := L ^ 2 * P₀.B₃ * (4 + 2 * K) with hDdef
  have hD : 0 < D := by positivity
  refine ⟨min cdl₁ (cax / D), lt_min hcdl₁ (div_pos hcax hD), ?_⟩
  intro cdl hcdl S n Q hSL hSame hϱ hn h27 hmc hM Y hY hY2 SY TY Yf Ym2 α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'
    hV hPl hA'b U' hReg hCrit hAx hUeq hA0 d
  obtain ⟨-, -, ε₁, hε₁0, hε₁, hOrb⟩ := hCE S n Q hSL hSame hϱ hn h27 hmc hM Y hY Y (layerSupport_self _ Y) α₀ α₁ hα₀ hα₁
    (hsmall.trans (hcdl.trans (min_le_left _ _))) U A' hUG hPl hA'b
  -- the numbers of the setting
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; have := R₀.three_le_L; nlinarith
  obtain ⟨hcol, hRM, -, hmM2⟩ := layerPair_TY_facts S n Q hn h27 hmc hM Y hY Y (layerSupport_self _ Y) hR₂2 hϱ
  -- `A' = 0`, so `𝐔 = U`
  have hA'0 : A' = fun _ => 0 := funext hA0
  have hVU : V = U := by rw [hV, hA'0, supportMove_zero]
  subst hVU
  subst hUeq
  set F := supportedConfigValue TY Yf (restrictSupport TY Yf U') with hFdef
  have hmM0 : S.mM ≠ 0 := by omega
  have hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    calc 2 * S.L ≤ 27 * S.L := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ S.R * S.L ^ S.mM := Nat.mul_le_mul h27 (Nat.le_self_pow hmM0 S.L)
  have haV0' : 0 ≤ Q.P.aV0 := by rw [e_aV0]; exact haV0.le
  -- `prop:comparison`(i): `U'|_Y` is minimal for its data
  have hdata : ∀ c ∈ retainedLayerBonds TY (TY.ef '' Yf),
      supportData hG SY Q.P Q.m₁_le Y (restrictSupport TY Yf U') c = layerData TY U' c :=
    fun c hc => supportSetting_restricted_data TY Yf hcol hRM U' c hc
  have hOrb' := orbit_congr hdata hOrb
  obtain ⟨hMinR, hRegR⟩ := restrict_minimal_of_critical G hG hGc hconn (S := S) hRMS TY rfl rfl rfl
    (fun j x hx => localisedDomain_subset S Q.P.m₁ Q.mc (n + 1) Y j hx) Yf hcol hRM Set.univ (fun _ _ _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) U'
    hReg.1 (regularField_baseBounds S U' haV0' hReg) hCrit hOrb'
  have hMinR' : SupportedMinimalField TY hG Yf Q.P.aV0 (layerData TY U') (restrictSupport TY Yf U') := hMinR
  have hRegR' : SupportedRegularField TY hG Yf (restrictSupport TY Yf U') (Q.P.B₃ * ε₁) := hRegR
  have hMin0 : SupportedMinimalField TY hG Yf Q.P.aV0 (layerData TY U') d.U₀ :=
    (supportedMinimal_congr hdata d.U₀).1 d.minimal
  -- `U₀ = (U'|_Y)^u`
  obtain ⟨u, hu, hfix, hrel⟩ := minimal_gauge_rel hOrb' hMinR' hMin0
  have hU0 : supportedConfigValue TY Yf d.U₀ = F.gauge u := by
    rw [← hrel]
    exact supportedConfigValue_gauge_of_fixes_determining TY Yf hcol hRM _ u hfix
  -- the transport data of `F`
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hL1' : (1 : ℝ) ≤ S.L := by rw [hSLr]; exact hL1
  have hpow2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1' hmM2
  have hpow1 : (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM :=
    calc (S.L : ℝ) = (S.L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1' (by omega)
  have hsum : (S.L : ℝ) ^ 2 * α₀ + (S.L : ℝ) * α₁ ≤ cdl := by
    have h1 : (S.L : ℝ) ^ 2 * α₀ ≤ (S.L : ℝ) ^ S.mM * α₀ := mul_le_mul_of_nonneg_right hpow2 hα₀.le
    have h2 : (S.L : ℝ) * α₁ ≤ (S.L : ℝ) ^ S.mM * α₁ := mul_le_mul_of_nonneg_right hpow1 hα₁.le
    have h3 : (S.L : ℝ) ^ S.mM * (α₀ + α₁) = (S.L : ℝ) ^ S.mM * α₀ + (S.L : ℝ) ^ S.mM * α₁ := by ring
    linarith only [h1, h2, h3, hsmall]
  have hcdl2 : cdl ≤ cax / D := hcdl.trans (min_le_right _ _)
  have hB₃0 : 0 ≤ P₀.B₃ := by linarith only [hB₃]
  have hε : (TY.L : ℝ) ^ 2 * (Q.P.B₃ * ε₁) ≤ cax := by
    have e1 : (TY.L : ℝ) = L := hSLr
    rw [e1, e_B₃]
    have h1 : ε₁ ≤ (4 + 2 * K) * cdl :=
      calc ε₁ ≤ (2 + 2 * (K + 1)) * ((S.L : ℝ) ^ 2 * α₀ + (S.L : ℝ) * α₁) := hε₁
        _ ≤ (2 + 2 * (K + 1)) * cdl := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (4 + 2 * K) * cdl := by ring
    have hB : 0 ≤ L ^ 2 * P₀.B₃ := by positivity
    have h2 : L ^ 2 * (P₀.B₃ * ε₁) ≤ D * cdl :=
      calc L ^ 2 * (P₀.B₃ * ε₁) = (L ^ 2 * P₀.B₃) * ε₁ := by ring
        _ ≤ (L ^ 2 * P₀.B₃) * ((4 + 2 * K) * cdl) := mul_le_mul_of_nonneg_left h1 hB
        _ = D * cdl := by rw [hDdef]; ring
    have h3 : D * cdl ≤ cax := by
      have := mul_le_mul_of_nonneg_left hcdl2 hD.le
      rwa [mul_div_cancel₀ _ hD.ne'] at this
    linarith only [h2, h3]
  have hhTY : hS TY = hS R₀ := by
    change (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  have hF : AxialTransportData G TY .mean F :=
    hAxC TY hhTY hRM Yf hcol (restrictSupport TY Yf U') (Q.P.B₃ * ε₁)
      (by rw [e_B₃]; exact mul_nonneg hB₃0 hε₁0) hε hRegR'
  -- `u = id` on `Y^{∼−2}`
  have hAxu : IsAxialGauge TY (F.gauge u) := hU0 ▸ d.axial
  have hu1 := gauge_one_of_tildeNeg_two_Y S n Q hn Y hY2 h27 hmc hM U' hAx hF u hu hfix hAxu
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have h21 : tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y ⊆ Y := fun z hz =>
    tildeNeg_subset S hs hMpos hp Y (tilde_tildeNeg_two S hs hMpos hp Y (Or.inl hz))
  refine ⟨fun μ x hx => ?_, fun x hx => ?_⟩
  · have e1 : d.critical μ x = (F.gauge u) μ x := by rw [chart_critical_self d, hU0]
    have h1 : u x = 1 := hu1 x hx.1
    have h2 : u (x + unit _ μ) = 1 := hu1 _ hx.2
    have h3 : F μ x = U' μ x := support_config_value_on TY Yf U' μ x ⟨h21 hx.1, h21 hx.2⟩
    rw [e1]
    simp only [Config.gauge]
    rw [h1, h2, one_mul, inv_one, mul_one]
    exact h3
  · rw [chart_transport_self d x]
    exact blockChainTransport_restrict_one_Y S n Q hn Y hY2 h27 hmc hM U' hAx x hx

end RetainedSmallField
end CoreLean

end
