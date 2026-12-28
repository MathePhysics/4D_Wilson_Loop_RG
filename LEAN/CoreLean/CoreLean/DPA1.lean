module

public import CoreLean.UnitFormDomains
public import CoreLean.LPV3d
public import CoreLean.BGA3
public import CoreLean.NearDataY
public import CoreLean.GridTransport
public import CoreLean.GridRegion

@[expose] public section

/-! # `lem:domain-pair-admissible`: the critical pair of a domain is admissible for the walks

BALABAN_CORE.tex, `lem:domain-pair-admissible` (l. 11311): for `Y ⊂ 𝒪` a union of cubes of `π_n` and the critical pair
`𝐔^Y = e^{ia₀𝓗}U₀` of `Y`, the quadruple `(𝐔^Y, 0, 0, J(𝐔^Y))`, with the current at the interior bonds of `Y`, is
admissible for `𝔔_{ΓX}`, and hence for `𝔔_X`, on `Y^{∼−2}`.

Lean form. The configuration part is that of `lem:layer-pair`(vi) (`layerPair_vi_T`), whose quadruple has the same
configuration `𝐔^Y` and the second entry `J(𝐔^Y)` at the interior bonds of `Y^{∼−2}`: the sets `𝔔'_Γ(□, r)`,
`𝔔_Y(□, r)` and the smallness part of `𝔔^γ_v(□)` read the configuration only (`qGamXT_congrU`). The second entry of the
core's quadruple is bounded by the current bound of `lem:layer-pair`(i) on the bonds of `Y^{∼−1}` in the unit
`a_{n+1}`, `a_{n+1}³‖J(𝐔^Y)‖ ≤ C_dl(α₀ + α₁)`, so that on the cubes `□ ∈ 𝒟_n` (`index_eq_of_near`, `Y ⊂ Ω_{n+1}`) its
size is at most `L^{−3}C_dl(α₀ + α₁)`. The conditions are those of `lem:layer-pair`(vi) at `z = 0` (the gauges of the real
part come from the Landau box at the cover box, `M_⋆^Γ`, `c'₅`, `B'₂`, as in `lem:background-admissible`, in place of the
core's `thm:minimiser`(iii) with `B₃`), and `C_j(α₀ + α₁) < γ` with `C_j = L^{−3}C_dl` in place of the core's
`2α₀ < γ`. The chart is that of the sequence localised to `Y`, which for `Y ⊂ Ω_{n+1}` is the minimal sequence of `Y`
of the domain pair (`localisedSeq_of_subset`).
* `qSmall_congrU`, `qY_congrU`, `qGam'_congrU`, `qGam'_sub_qY`, `domain_pair_admissible`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

lemma qSmall_congrU (G : GaugeGroup N) {c : ℝ} {m : ℕ} {q : Cube S hM hR} {Φ Φ' : Quad S N} (h : Φ.U = Φ'.U) :
    Φ ∈ QSmall G c m q ↔ Φ' ∈ QSmall G c m q := by
  simp only [QSmall, Set.mem_ofPred_eq, h]

lemma qY_congrU (G : GaugeGroup N) {ccube cE : ℝ} {RX : ℕ} {q : Cube S hM hR} {r : ℕ} {Φ Φ' : Quad S N}
    (h : Φ.U = Φ'.U) : Φ ∈ QY (hM := hM) (hR := hR) G ccube cE RX q r ↔ Φ' ∈ QY G ccube cE RX q r := by
  unfold QY
  split_ifs
  · exact and_congr (qSmall_congrU G h) (qSmall_congrU G h)
  · exact qSmall_congrU G h
  · exact Iff.rfl

lemma qGam'_congrU (G : GaugeGroup N) {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' : ℝ}
    {q : Cube S hM hR} {r : ℕ} {Φ Φ' : Quad S N} (h : Φ.U = Φ'.U) :
    Φ ∈ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r ↔
      Φ' ∈ QGam' G ccube cE RX cGam RW n cGam' q r := by
  unfold QGam' QGam
  split_ifs
  · exact qSmall_congrU G h
  · exact and_congr (qY_congrU G h) (qSmall_congrU G h)
  · exact qY_congrU G h

/-- `𝔔'_Γ(□, r) ⊂ 𝔔_Y(□, r)` for `c'_Γ ≤ c_E ≤ c_cube`. -/
lemma qGam'_sub_qY (G : GaugeGroup N) {ccube cE : ℝ} {RX : ℕ} {cGam : ℝ} {RW n : ℕ} {cGam' : ℝ}
    (h1 : cGam' ≤ cE) (h2 : cE ≤ ccube) (q : Cube S hM hR) (r : ℕ) :
    QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r ⊆ QY G ccube cE RX q r := by
  intro Φ hΦ
  unfold QGam' at hΦ
  split_ifs at hΦ with hr
  · obtain ⟨rfl, -⟩ := hr
    unfold QY
    split_ifs with h0 h0'
    · subst h0
      exact ⟨qSmall_mono_c (h1.trans h2) hΦ, qSmall_mono_c h1 hΦ⟩
    · subst h0'
      exact qSmall_mono_c h1 hΦ
    · trivial
  · exact qGam_sub_QY G ccube cE RX cGam q r hΦ

end WalkFamilies


namespace WalkLocal

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `|Ad_{(e^{iA}U₀)^{±1}}Z| ≤ e^{2|A|}|Z|` for `U₀` unitary. -/
lemma Ad_bond_exp_le {U0 : GLN} (hU0 : (U0 : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (A : Mat) (Z : Mat) :
    ‖Ad (expU (Complex.I • A) * U0) Z‖ ≤ Real.exp (2 * ‖A‖) * ‖Z‖ ∧
      ‖Ad (expU (Complex.I • A) * U0)⁻¹ Z‖ ≤ Real.exp (2 * ‖A‖) * ‖Z‖ := by
  have hinv : (expU (Complex.I • A))⁻¹ = expU (Complex.I • (-A)) := by rw [expU_inv, smul_neg]
  have h1 := norm_expU_le A
  have h2 : ‖((expU (Complex.I • A))⁻¹ : GLN).val‖ ≤ Real.exp ‖A‖ := by
    rw [hinv]; exact (norm_expU_le (-A)).trans (le_of_eq (by rw [norm_neg]))
  have hE : Real.exp ‖A‖ * Real.exp ‖A‖ = Real.exp (2 * ‖A‖) := by rw [← Real.exp_add]; ring_nf
  have hb : ∀ Y : Mat, ‖Ad (expU (Complex.I • A)) Y‖ ≤ Real.exp (2 * ‖A‖) * ‖Y‖ ∧
      ‖Ad (expU (Complex.I • A))⁻¹ Y‖ ≤ Real.exp (2 * ‖A‖) * ‖Y‖ := by
    intro Y
    have hY := norm_nonneg Y
    have he0 := Real.exp_pos ‖A‖
    constructor
    · refine (CoreLean.GroupMean.norm_Ad_le _ Y).trans ?_
      calc ‖((expU (Complex.I • A) : GLN) : Mat)‖ * ‖Y‖ * ‖(((expU (Complex.I • A))⁻¹ : GLN) : Mat)‖
          ≤ Real.exp ‖A‖ * ‖Y‖ * Real.exp ‖A‖ := by gcongr
        _ = Real.exp (2 * ‖A‖) * ‖Y‖ := by rw [← hE]; ring
    · refine (CoreLean.GroupMean.norm_Ad_le _ Y).trans ?_
      rw [inv_inv]
      calc ‖(((expU (Complex.I • A))⁻¹ : GLN) : Mat)‖ * ‖Y‖ * ‖((expU (Complex.I • A) : GLN) : Mat)‖
          ≤ Real.exp ‖A‖ * ‖Y‖ * Real.exp ‖A‖ := by gcongr
        _ = Real.exp (2 * ‖A‖) * ‖Y‖ := by rw [← hE]; ring
  constructor
  · rw [Ad_mul]
    exact ((hb (Ad U0 Z)).1).trans (le_of_eq (by rw [SupportCont.opNorm_Ad_unitary hU0]))
  · rw [mul_inv_rev, Ad_mul]
    refine (le_of_eq (SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv hU0) _)).trans ?_
    exact (hb Z).2

/-- **The transport along a path of a moved configuration**: for `e^{iB}U₀` with `U₀` unitary and `|B| ≤ δ` at the bonds
of a path `γ`, `|Ad_{(e^{iB}U₀)(γ)}Z| ≤ e^{2δ|γ|}|Z|`. -/
lemma norm_Ad_hol_moved_le {n : ℕ} [NeZero n] (U0 : Config N n) (hU0 : ∀ μ x, ((U0 μ x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B : Fin 4 → Site n → Mat) {δ : ℝ} (γ : List (Bond n))
    (hδ : ∀ b ∈ γ, ‖B b.dir (if b.pos then b.site else b.site - unit n b.dir)‖ ≤ δ) (Z : Mat) :
    ‖Ad ((AverageHolo.moveC U0 B).hol γ) Z‖ ≤ Real.exp (2 * δ * γ.length) * ‖Z‖ := by
  induction γ generalizing Z with
  | nil => simp [Config.hol, Ad]
  | cons b γ ih =>
    rw [LatticePaths.hol_cons, Ad_mul]
    have hb := hδ b (by simp)
    have hγ := ih (fun b' hb' => hδ b' (List.mem_cons_of_mem _ hb')) Z
    have hW : ∀ Y : Mat, ‖Ad ((AverageHolo.moveC U0 B).val b) Y‖ ≤ Real.exp (2 * δ) * ‖Y‖ := by
      intro Y
      have hle : Real.exp (2 * ‖B b.dir (if b.pos then b.site else b.site - unit n b.dir)‖) ≤ Real.exp (2 * δ) :=
        Real.exp_le_exp.2 (by linarith)
      unfold Config.val
      cases hpos : b.pos
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h := (Ad_bond_exp_le (hU0 b.dir (b.site - unit n b.dir)) (B b.dir (b.site - unit n b.dir)) Y).2
        simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hle
        exact h.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      · simp only [↓reduceIte]
        have h := (Ad_bond_exp_le (hU0 b.dir b.site) (B b.dir b.site) Y).1
        simp only [hpos, ↓reduceIte] at hle
        exact h.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    calc ‖Ad ((AverageHolo.moveC U0 B).val b) (Ad ((AverageHolo.moveC U0 B).hol γ) Z)‖
        ≤ Real.exp (2 * δ) * ‖Ad ((AverageHolo.moveC U0 B).hol γ) Z‖ := hW _
      _ ≤ Real.exp (2 * δ) * (Real.exp (2 * δ * γ.length) * ‖Z‖) :=
          mul_le_mul_of_nonneg_left hγ (Real.exp_pos _).le
      _ = Real.exp (2 * δ * (b :: γ).length) * ‖Z‖ := by
          rw [← mul_assoc, ← Real.exp_add]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring_nf

end WalkLocal

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  WalkFamilies WalkBridge PartitionUnity RetainedUnit GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `e^{1/4} < 2`. -/
theorem exp_quarter_lt_two : Real.exp (1 / 4) < 2 := by
  have h1 := Real.exp_one_lt_d9
  have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  by_contra hc
  push Not at hc
  have h16 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hc 4
  rw [h4] at h16
  norm_num at h16
  linarith only [h1, h16]

/-- The transport bound `‖Ad(hol γ)Z‖ ⩽ e^{1/4}‖Z‖` of `domain_pair_admissible`, weakened to `⩽ 2‖Z‖`. -/
theorem hol_bound_two {Z : Matrix (Fin N) (Fin N) ℂ} {x : ℝ} (h : x ≤ Real.exp (1 / 4) * ‖Z‖) : x ≤ 2 * ‖Z‖ :=
  h.trans (mul_le_mul_of_nonneg_right exp_quarter_lt_two.le (norm_nonneg Z))

open Classical in
/-- **The critical pair of `Y` is admissible for the walks**, for `Y` a union of cubes of `π_n` in the layers: the
general form of `lem:domain-pair-admissible`, with the unit of the cubes of the walks bounded by `c_u` times the unit of
the bonds (`hunit`), and the transports bounded along the paths of at most `L^m` bonds in `Y^{∼−1} ∩ Ω_j`, `m ⩽ j`
(see the module documentation). -/
theorem crit_pair_admissible (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
  ∃ (cdl Cdl c5' B2' ϱs Cj : ℝ), 0 < cdl ∧ 0 < Cdl ∧ 0 < c5' ∧ 0 < B2' ∧ 0 < Cj ∧
  ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    (hn : n < S.k) → S.Ω (n + 2) = ∅ →
    (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), Q.layer.Mw = (S.L : ℝ) ^ mw → Q.layer.RW = RW →
    ϱs ≤ (S.L : ℝ) ^ mw →
  ∀ hC : RetainedBaseCells (oldSeq S n) mw,
  let T' := walkSeq S n mw hmw hC
  ∀ (hM : 12 ≤ T'.L ^ T'.mM) (hR : 12 * T'.L ≤ T'.R)
    {ΩD : Set (Tor (ellT (T').L (T').mT))} (hD : GridDirichlet T' hM hR ΩD) [Fact (S.IsWide ΩD)],
  ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
    ccube ≤ 1 / 48 → 0 < γ → 0 < β → β < 1 →
  ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
  ∀ W : Set (Site (SequenceAverages.N0 S)), IsWalkSupport S n mw RW ΩD W → Y ∩ latSupport S W ⊆ Ys →
  let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
  let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
  let Yf := SeqDom.ef TY ⁻¹' Ys
  ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
  ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
    (∀ b, U b ∈ G.carrier) → (∀ b, V b = expU ((Complex.I * aC TY) • A' b) * U b) → (∀ b, A' b ∈ G.lieC) →
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ α₁) →
  ∀ d : SupportChart hG SY Q.P Q.m₁_le Ys U V,
  let Ym := SeqDom.ef T' ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y
  let UY : Config N (SequenceAverages.N0 T') := d.critical
  let pY : Form1 N (SequenceAverages.N0 T') :=
    fun μ x => if IsInteriorBond T' (SeqDom.ef T' ⁻¹' Ys) μ x then current (aC T') hG UY μ x else 0
  let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁
  ∀ cu : ℝ, 0 ≤ cu →
  (∀ q, (toDomainsDirichlet T' hM hR hD).InD q → enl q 9 ⊆ Ym → ∀ (μ : Fin 4) (x : Site (SequenceAverages.N0 T')),
    x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 → sp S.L S.k q.1 ≤ cu * bondUnit S μ x) →
  Mstar * Cdl * (α₀ + α₁) ≤ c5' → 16 * (S.L : ℝ) ^ 3 * Cdl * (α₀ + α₁) < γ →
    2 * (S.L : ℝ) ^ 2 * B2' * Mstar * Cdl * (α₀ + α₁) + (S.L : ℝ) ^ 2 * Cdl * α₁ < cGam' →
    Cj * cu ^ 3 * (α₀ + α₁) < γ →
    WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) Ym
      ⟨UY, 0, 0, pY⟩ ∧
    WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Ym ⟨UY, 0, 0, pY⟩ ∧
    ∀ j m : ℕ, 1 ≤ j → m ≤ j → ∀ γ' : List (Bond (SequenceAverages.N0 T')),
      (∀ b ∈ γ', SeqDom.ef T' b.site ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∧
        SeqDom.ef T' b.plus ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∧
        SeqDom.ef T' b.site ∈ S.Ω j ∧ SeqDom.ef T' b.plus ∈ S.Ω j) →
      γ'.length ≤ S.L ^ m → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ Real.exp (1 / 4) * ‖Z‖ := by
  obtain ⟨cdl₁, Cdl₁, c5', B2', ϱs, hcdl₁, hCdl₁, hc5', hB2', hVI⟩ := layerPair_vi_T G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cdl₀, Cdl₀, hcdl₀, hCdl₀, hI⟩ := layerPair_i G hG hGc hconn R₀ P₀ hP₀
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  set cdl := min cdl₁ (min cdl₀ (1 / (8 * Cdl₀))) with hcdldef
  have hcdl : 0 < cdl := lt_min hcdl₁ (lt_min hcdl₀ (by positivity))
  have hc1 : cdl ≤ cdl₁ := min_le_left _ _
  have hc0 : cdl ≤ cdl₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hCc : Cdl₀ * cdl ≤ 1 / 8 := by
    have h : cdl ≤ 1 / (8 * Cdl₀) := (min_le_right _ _).trans (min_le_right _ _)
    have : Cdl₀ * cdl ≤ Cdl₀ * (1 / (8 * Cdl₀)) := mul_le_mul_of_nonneg_left h hCdl₀.le
    rwa [show Cdl₀ * (1 / (8 * Cdl₀)) = 1 / 8 by field_simp] at this
  refine ⟨cdl, Cdl₁, c5', B2', ϱs, Cdl₀, hcdl, hCdl₁, hc5', hB2', hCdl₀, ?_⟩
  intro S n Q hSL hSame hϱ hn hS2 h27 hmc hM2 hT10 mw RW hmw hMw hRW hϱs hC T' hM hR ΩD hD hWD ccube cE cGam cGam' γ β RX
    hc0' hc1' hc2' hc3' hc48 hγ hβ hβ1 Y hY Ys hYs W hWs hYW SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hV hA'lie hPl0 hA0 d Ym UY
    pY Mstar cu hcu hunit hz1 hz2 hz3 hJγ
  -- the admissibility of the quadruple of `lem:layer-pair`(vi) at `z = 0`
  have hn0 : (1 : ℝ) + ‖(0 : ℂ)‖ = 1 := by rw [norm_zero, add_zero]
  obtain ⟨hAdm, -⟩ := hVI S n Q hSL hSame hϱ hn hS2 h27 hmc hM2 hT10 mw RW hmw hMw hRW hϱs hC hM hR hD ccube cE cGam
    cGam' γ β RX hc0' hc1' hc2' hc3' hc48 hγ hβ hβ1 Y hY Ys hYs W hWs hYW α₀ α₁ hα₀ hα₁ (hsmall.trans hc1) U V A' hUG hV hA'lie hPl0
    hA0 d 0 hz1 (by rw [hn0, mul_one]; exact hz2) (by rw [hn0, mul_one]; exact hz3)
  -- the current bound of `lem:layer-pair`(i) on `Y^{∼−1}`
  have hVeq : V = supportMove U A' := funext hV
  obtain ⟨-, hall⟩ := hI cdl Cdl₀ hcdl hc0 le_rfl hCc S n Q hSL hSame hϱ hn hS2 h27 hmc hM2 Y hY Ys hYs α₀ α₁ hα₀ hα₁
    hsmall U V A' hUG hA'lie hVeq hPl0 hA0
  obtain ⟨-, -, -, -, hCa, -, hfield, -, hcur⟩ := hall d
  -- `Y^{∼−2} ⊂ Y^{∼−1} ⊂ Y`
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have h21 : ∀ z, z ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y → z ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y :=
    fun z hz => tilde_tildeNeg_two S hs hMpos hp Y (Or.inl hz)
  have hmM1 : 1 ≤ S.mM := by
    by_contra h0
    have h00 : S.mM = 0 := by omega
    rw [h00, pow_zero] at hM2
    have h1 : 0 < S.L ^ Q.mc := pow_pos S.Lpos _
    have h2 : 2 * (27 + S.L) ≤ 2 * (27 + S.L) * S.L ^ Q.mc := Nat.le_mul_of_pos_right _ h1
    omega
  -- the size of the second entry on the cubes of the walks in `Y^{∼−2}`
  have hvx : ∀ q, (toDomainsDirichlet T' hM hR hD).InD q → enl q 9 ⊆ Ym →
      vxSize q β (⟨UY, 0, 0, pY⟩ : Quad T' N) < γ := by
    intro q hq hq9
    have hspq := Lattices.sp_pos (k := S.k) S.Lpos q.1
    have hnn : 0 ≤ Cdl₀ * (α₀ + α₁) * cu ^ 3 / sp S.L S.k q.1 ^ 3 :=
      div_nonneg (mul_nonneg (by positivity) (pow_nonneg hcu 3)) (by positivity)
    have hpb : supIn (S := T') pY (bondIn (enl q 9)) ≤ Cdl₀ * (α₀ + α₁) * cu ^ 3 / sp S.L S.k q.1 ^ 3 := by
      refine Real.sSup_le (fun y ⟨a, ha, hya⟩ => ?_) hnn
      rw [← hya]
      obtain ⟨μ, x⟩ := a
      have hx1 : S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y := h21 _ (hq9 ha.1)
      have hx2 : S.ef (x + unit _ μ) ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y := h21 _ (hq9 ha.2)
      -- the points within `a₀` of the cube lie in `Y ∩ W`
      have hnear : ∀ z y : Site (SequenceAverages.N0 S), S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y →
          y ∈ enl q 9 → dist (S.ef z) (S.ef y) ≤ a0 S → S.ef z ∈ Ys := fun z y hy1 hy hd => by
        exact hYW ⟨neighbour_mem_of_tildeNeg S hn.le hmM1 hy1 hd,
          ef_mem_latSupport.2 (hWs.near_enl hq (Nat.zero_le _) hy z hd)⟩
      have hself : ∀ y : Site (SequenceAverages.N0 S), dist (S.ef y) (S.ef y) ≤ a0 S := fun y => by
        rw [dist_self]; exact (SequenceAverages.a0_pos S).le
      have h6 : SupportCont.Six (PlaqIn (S.ef ⁻¹' Ys)) μ x :=
        six_of_near S (hnear x x hx1 ha.1 (hself x)) (hnear _ _ hx2 ha.2 (hself _)) (fun z hz => hnear z x hx1 ha.1 hz)
          fun z hz => hnear z _ hx2 ha.2 hz
      have hJ := (hcur μ x ⟨⟨hx1, hnear x x hx1 ha.1 (hself x)⟩, ⟨hx2, hnear _ _ hx2 ha.2 (hself _)⟩⟩ h6).2
      -- `a_j ⩽ c_u·a(b)` at the bonds of the cube
      have hbu : sp S.L S.k q.1 ≤ cu * bondUnit S μ x := hunit q hq hq9 μ x ha.1 ha.2
      have hJ' : ‖current (aC TY) hG d.critical μ x‖ ≤ Cdl₀ * (α₀ + α₁) * cu ^ 3 / sp S.L S.k q.1 ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have h3 : sp S.L S.k q.1 ^ 3 ≤ (cu * bondUnit S μ x) ^ 3 := pow_le_pow_left₀ hspq.le hbu 3
        calc ‖current (aC TY) hG d.critical μ x‖ * sp S.L S.k q.1 ^ 3
            ≤ ‖current (aC TY) hG d.critical μ x‖ * (cu * bondUnit S μ x) ^ 3 :=
              mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = cu ^ 3 * (bondUnit S μ x ^ 3 * ‖current (aC TY) hG d.critical μ x‖) := by ring
          _ ≤ cu ^ 3 * (Cdl₀ * (α₀ + α₁)) := mul_le_mul_of_nonneg_left hJ (pow_nonneg hcu 3)
          _ = Cdl₀ * (α₀ + α₁) * cu ^ 3 := by ring
      show ‖pY μ x‖ ≤ _
      simp only [pY]
      split_ifs
      · exact hJ'
      · rw [norm_zero]; exact hnn
    have e3 : sp S.L S.k q.1 ^ 3 * (Cdl₀ * (α₀ + α₁) * cu ^ 3 / sp S.L S.k q.1 ^ 3) = Cdl₀ * cu ^ 3 * (α₀ + α₁) := by
      field_simp
    have hle : vxSize q β (⟨UY, 0, 0, pY⟩ : Quad T' N) ≤ Cdl₀ * cu ^ 3 * (α₀ + α₁) := by
      unfold vxSize
      have hspq' : sp T'.L T'.k (q.1 : ℕ) = sp S.L S.k q.1 := rfl
      rw [hspq']
      calc _ ≤ 0 + 0 + Cdl₀ * cu ^ 3 * (α₀ + α₁) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
                (add_nonpos (supIn_zero (N := N) _) (holdIn_zero (N := N) _ _ _ _ _))
            · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
                (add_nonpos (supIn_zero (N := N) _) (holdIn_zero (N := N) _ _ _ _ _))
            · rw [← e3]; exact mul_le_mul_of_nonneg_left hpb (pow_nonneg hspq.le 3)
        _ = Cdl₀ * cu ^ 3 * (α₀ + α₁) := by ring
    exact hle.trans_lt hJγ
  -- the admissibility
  have key : ∀ q r, (toDomainsDirichlet T' hM hR hD).InD q → r ≤ RW → enl q (r + 9) ⊆ Ym →
      (⟨UY, 0, 0, pY⟩ : Quad T' N) ∈ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r ∧
      (⟨UY, 0, 0, pY⟩ : Quad T' N) ∈ QvT (hM := hM) (hR := hR) G ccube γ β q r := by
    intro q r hq hr hsub
    have h'' := hAdm q r hq hr hsub
    unfold QGamXT at h''
    have tG : ∀ Φ Φ' : Quad T' N, Φ.U = Φ'.U → Φ ∈ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r →
        Φ' ∈ QGam' (hM := hM) (hR := hR) G ccube cE RX cGam RW n cGam' q r := fun Φ Φ' h => (qGam'_congrU G h).1
    have tS : ∀ Φ Φ' : Quad T' N, Φ.U = Φ'.U → Φ ∈ QSmall G ccube 9 q → Φ' ∈ QSmall G ccube 9 q :=
      fun Φ Φ' h => (qSmall_congrU G h).1
    refine ⟨tG _ _ (by rfl) h''.1, ?_⟩
    have h2 := h''.2
    unfold QvT at h2 ⊢
    split_ifs at h2 ⊢ with h0
    · subst h0
      exact ⟨tS _ _ (by rfl) h2.1, hvx q hq hsub⟩
    · trivial
  refine ⟨fun q r hq hr hsub => ?_, fun q r hq hr hsub => ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := key q r hq hr hsub
    exact ⟨k1, k2⟩
  · obtain ⟨k1, k2⟩ := key q r hq hr hsub
    exact ⟨qGam'_sub_qY G (hc1'.trans hc2') hc3' q r k1, k2⟩
  -- the transports along the paths in `Y^{∼−1} ∩ Ω_j`
  intro j m hj1 hmj γ' hγ' hlen Z
  have hU0G : ∀ μ x, supportedConfigValue TY Yf d.U₀ μ x ∈ G.carrier := by
    intro μ x
    unfold supportedConfigValue
    split_ifs
    · exact d.minimal.2.1.1 _
    · exact G.carrier.one_mem
  have ha0 : (0 : ℝ) < a0 S := by unfold a0; exact eta_pos S.Lpos
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  set δ : ℝ := a0 S * (Cdl₀ * α₁) / sp S.L S.k j with hδdef
  have hδx : ∀ μ (x' : Site (SequenceAverages.N0 T')),
      SeqDom.ef T' x' ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y → SeqDom.ef T' x' ∈ S.Ω j →
      ‖(aC TY • d.field) μ x'‖ ≤ δ := by
    intro μ x' hx'Y hx'j
    have hf := hfield x' ⟨hx'Y, hYs.mem_of_omega hj1 (tildeNeg_subset S hs hMpos hp Y hx'Y) hx'j⟩ μ μ
    have hvb : sp S.L S.k j ≤ vectorBlockSpacing S x' := WalkFamilies.sp_le_vectorBlockSpacing S hx'j
    have hF1 : vectorBlockSpacing S x' * ‖d.field μ x'‖ ≤ Cdl₀ * α₁ :=
      (le_add_of_nonneg_right (by positivity)).trans hf
    have hF : sp S.L S.k j * ‖d.field μ x'‖ ≤ Cdl₀ * α₁ :=
      (mul_le_mul_of_nonneg_right hvb (norm_nonneg _)).trans hF1
    have e1 : ‖(aC TY • d.field) μ x'‖ = a0 S * ‖d.field μ x'‖ := by
      show ‖aC TY • d.field μ x'‖ = _
      rw [norm_smul]
      congr 1
      show ‖(((a0 S : ℝ) : ℂ))‖ = a0 S
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    rw [e1, hδdef, le_div_iff₀ hspj]
    have := mul_le_mul_of_nonneg_left hF ha0.le
    linarith only [this]
  have hδb : ∀ b ∈ γ', ‖(aC TY • d.field) b.dir (if b.pos then b.site else b.site - unit _ b.dir)‖ ≤ δ := by
    intro b hb
    obtain ⟨h1, h2, h3, h4⟩ := hγ' b hb
    cases hp : b.pos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine hδx _ _ ?_ ?_
      · convert h2 using 3
        simp only [Bond.plus, hp, Bool.false_eq_true, ↓reduceIte]
        rfl
      · convert h4 using 3
        simp only [Bond.plus, hp, Bool.false_eq_true, ↓reduceIte]
        rfl
    · simp only [↓reduceIte]
      exact hδx _ _ h1 h3
  have hU0u : ∀ μ x, ((supportedConfigValue TY Yf d.U₀ μ x : Matˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun μ x => G.unitary _ (hU0G μ x)
  have hmain := WalkLocal.norm_Ad_hol_moved_le (supportedConfigValue TY Yf d.U₀) hU0u (aC TY • d.field) γ' hδb Z
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg Z))
  -- `e^{2δ|γ'|} ⩽ e^{2C_dlα₁} ⩽ e^{1/4}`, as `a₀L^m ⩽ a₀L^j = a_j`
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hlen' : (γ'.length : ℝ) ≤ (S.L : ℝ) ^ m := by exact_mod_cast hlen
  have hsj : a0 S * (S.L : ℝ) ^ j = sp S.L S.k j := by unfold sp a0; ring
  have hδL : δ * (S.L : ℝ) ^ m ≤ Cdl₀ * α₁ := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hspj, ← hsj]
    have hLm : (S.L : ℝ) ^ m ≤ (S.L : ℝ) ^ j := pow_le_pow_right₀ hL1 hmj
    have := mul_le_mul_of_nonneg_left hLm (show 0 ≤ a0 S * (Cdl₀ * α₁) by positivity)
    linarith only [this]
  have h2 : 2 * δ * γ'.length ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hlen' hδ0
    linarith only [this, hδL, hCa]
  exact Real.exp_le_exp.2 h2

open Classical in
/-- **`lem:domain-pair-admissible`** (see the module documentation): `crit_pair_admissible` for `Y ⊂ Ω_{n+1}`, where
the cubes of the walks in `Y^{∼−2}` are cubes of `π_n` (`index_eq_of_near`) and the units of the bonds are at least
`a_{n+1} = La_n` (`c_u = L^{−1}`). -/
theorem domain_pair_admissible (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
  ∃ (cdl Cdl c5' B2' ϱs Cj : ℝ), 0 < cdl ∧ 0 < Cdl ∧ 0 < c5' ∧ 0 < B2' ∧ 0 < Cj ∧
  ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    (hn : n < S.k) → S.Ω (n + 2) = ∅ →
    (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), Q.layer.Mw = (S.L : ℝ) ^ mw → Q.layer.RW = RW →
    ϱs ≤ (S.L : ℝ) ^ mw →
  ∀ hC : RetainedBaseCells (oldSeq S n) mw,
  let T' := walkSeq S n mw hmw hC
  ∀ (hM : 12 ≤ T'.L ^ T'.mM) (hR : 12 * T'.L ≤ T'.R)
    {ΩD : Set (Tor (ellT (T').L (T').mT))} (hD : GridDirichlet T' hM hR ΩD) [Fact (S.IsWide ΩD)],
  ∀ (ccube cE cGam cGam' γ β : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
    ccube ≤ 1 / 48 → 0 < γ → 0 < β → β < 1 →
  ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y → Y ⊆ S.Ω (n + 1) →
  let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
  let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
  let Yf := SeqDom.ef TY ⁻¹' Y
  ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
  ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
    (∀ b, U b ∈ G.carrier) → (∀ b, V b = expU ((Complex.I * aC TY) • A' b) * U b) → (∀ b, A' b ∈ G.lieC) →
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ α₁) →
  ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
  let Ym := SeqDom.ef T' ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y
  let UY : Config N (SequenceAverages.N0 T') := d.critical
  let pY : Form1 N (SequenceAverages.N0 T') :=
    fun μ x => if IsInteriorBond T' (SeqDom.ef T' ⁻¹' Y) μ x then current (aC T') hG UY μ x else 0
  let Mstar : ℝ := (2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ Q.P.m₁
  Mstar * Cdl * (α₀ + α₁) ≤ c5' → 16 * (S.L : ℝ) ^ 3 * Cdl * (α₀ + α₁) < γ →
    2 * (S.L : ℝ) ^ 2 * B2' * Mstar * Cdl * (α₀ + α₁) + (S.L : ℝ) ^ 2 * Cdl * α₁ < cGam' →
    Cj * (α₀ + α₁) < γ →
    WalkFamilies.Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) Ym
      ⟨UY, 0, 0, pY⟩ ∧
    WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Ym ⟨UY, 0, 0, pY⟩ ∧
    ∀ γ' : List (Bond (SequenceAverages.N0 T')),
      (∀ b ∈ γ', SeqDom.ef T' b.site ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∧
        SeqDom.ef T' b.plus ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y) →
      γ'.length ≤ S.L ^ n → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ Real.exp (1 / 4) * ‖Z‖ := by
  obtain ⟨cdl, Cdl, c5', B2', ϱs, Cj, hcdl, hCdl, hc5', hB2', hCj, hgen⟩ :=
    crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  refine ⟨cdl, Cdl, c5', B2', ϱs, Cj / (R₀.L : ℝ) ^ 3, hcdl, hCdl, hc5', hB2', by positivity, ?_⟩
  intro S n Q hSL hSame hϱ hn hS2 h27 hmc hM2 hT10 mw RW hmw hMw hRW hϱs hC T' hM hR ΩD hD hWD ccube cE cGam cGam' γ β RX
    hc0' hc1' hc2' hc3' hc48 hγ hβ hβ1 Y hY hYO SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hV hA'lie hPl0 hA0 d Ym UY
    pY Mstar hz1 hz2 hz3 hJγ
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hspL : sp S.L S.k (n + 1) = (S.L : ℝ) * sp S.L S.k n := by unfold sp; ring
  -- `Y^{∼−2} ⊂ Y^{∼−1} ⊂ Y`
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have h21 : ∀ z, z ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y → z ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y :=
    fun z hz => tilde_tildeNeg_two S hs hMpos hp Y (Or.inl hz)
  have h10 : ∀ z, z ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y → z ∈ Y :=
    fun z hz => tildeNeg_subset S hs hMpos hp Y hz
  -- the cubes of the walks in `Y^{∼−2}` are cubes of `π_n`, the units of their bonds at least `a_{n+1} = La_n`
  have hunit : ∀ q, (toDomainsDirichlet T' hM hR hD).InD q → enl q 9 ⊆ Ym → ∀ (μ : Fin 4)
      (x : Site (SequenceAverages.N0 T')), x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 →
      sp S.L S.k q.1 ≤ (S.L : ℝ)⁻¹ * bondUnit S μ x := by
    intro q hq hq9 μ x hx0 hx1
    have hz0 : ciSite (T := T') (hM := hM) (hR := hR) q ∈ enl q 9 := ciSite_mem_enl q 9
    have hlev : (q.1 : ℕ) = n :=
      index_eq_of_near S hn mw hmw hC hD (by omega) q hq (ciSite (T := T') (hM := hM) (hR := hR) q)
        (ciSite_mem_enl q 0) (x' := S.ef (ciSite (T := T') (hM := hM) (hR := hR) q))
        (hYO (h10 _ (h21 _ (hq9 hz0)))) (by rw [dist_self]; exact hspn.le)
    have hbu : sp S.L S.k (n + 1) ≤ bondUnit S μ x :=
      bondUnit_ge_sp S (hYO (h10 _ (h21 _ (hq9 hx0)))) (hYO (h10 _ (h21 _ (hq9 hx1))))
    rw [hlev, le_inv_mul_iff₀ hLpos, ← hspL]
    exact hbu
  have hCj : Cj * ((S.L : ℝ)⁻¹) ^ 3 * (α₀ + α₁) < γ := by
    rw [inv_pow, ← div_eq_mul_inv, hSLr]; exact hJγ
  obtain ⟨h1, h2, h3⟩ := hgen S n Q hSL hSame hϱ hn hS2 h27 hmc hM2 hT10 mw RW hmw hMw hRW hϱs hC hM hR hD ccube cE
    cGam cGam' γ β RX hc0' hc1' hc2' hc3' hc48 hγ hβ hβ1 Y hY Y (layerSupport_self _ Y) Set.univ
    (isWalkSupport_univ S n mw RW ΩD) Set.inter_subset_left α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hV hA'lie hPl0 hA0 d
    ((S.L : ℝ)⁻¹) (by positivity) hunit hz1 hz2 hz3 hCj
  refine ⟨h1, h2, fun γ' hγ' hlen Z => h3 (n + 1) n (Nat.le_add_left 1 n) (Nat.le_succ n) γ' (fun b hb => ⟨(hγ' b hb).1, (hγ' b hb).2,
    hYO (h10 _ (hγ' b hb).1), hYO (h10 _ (hγ' b hb).2)⟩) hlen Z⟩

end RetainedSmallField
end CoreLean

end
