module

public import CoreLean.BlockExtensionScales
public import CoreLean.LocalUnitsFinal

@[expose] public section

/-! # `lem:block-extension`

BALABAN_CORE.tex, l. 10260–10301. The constants are fixed by `L = R₀.L`, `G`, `β`, `c_cube` and `a_w`: the chart of
`prop:divergence-operators` at `L` (as in `local_units`: `retained_divergence_operators_with_chart` with
`c_avg = c₆ = 1`, `c_S = retainedVectorSchauderGaugeCutoff N`), which supplies `P, a, θ, C_Q, κ, γ_b, C_T, C_P, C_R`;
`c_E` the least of `1/256`, `c_cube`, `c_cube/(9L² + 27L⁴)`, `a_w/(27L²)`, and the cutoff of the regular setting over
`27L²`; `C_E = 27L²`, `C_χ = 4`; `m₀ = m_sf`, `M_w ≥ L³`, `e₀` with `L^{e₀}` above the thresholds of the reblocked
sequence.

* (i) `qY_localDomains`: `𝔔_Y(□, 0) = 𝔔_u(□) ∩ {α + α₁ < c_E}` and `𝔔_Y(□, R_X)` depend on the configuration on their
  cubes only and are open (`qSmall_open`, `c_E ≤ 1/256`, `c_E ≤ c_cube`).
* (a)–(c) at a quadruple admissible on `□̃^{R_X+9}`: its restriction to `□̃^{32L+9}` is small with `α + α₁ < c_E`;
  `cut_extension` with `K = 32L` gives `v` and `𝐁`; (a) is its agreement on `□̃^{32L}`; (b) is `reg_of_cut` and
  `adm_of_cut` (the sites of `□̃^{32L+1}` have scales at most `j + 1`, `not_mem_Ω2_of_enl`, from the separation
  `R ≥ 27(20 + 2R_W)L`); (c) is `WalkConfig` with `U₀ = id`, `α₀ = 0`, `α₁ = α₁^♭`, and the chart of the old sequence
  regarded with the block size `M_1 = L^{m_sf}` at `(𝐔^♭, 0)`: the background setting from
  `retained_regular_pair_setting` (the trivial gauge field, `ε_p = 0`, `α₁^♭` below the regular cutoff), then
  `prop:divergence-operators` with the second entry `0`.
* (d) is `cut_extension` with `a_j‖𝐁‖ + a_j²‖∇_{id}𝐁‖ ≤ 36(α + α₁) ≤ 16(3 + C_χ)c`. -/

open scoped Matrix.Norms.L2Operator
open Filter

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- The cutoff of the regular setting depends on the sequence through `L` only. -/
lemma regCutoff_cast {S T : SeqDom} (h : S.L = T.L) (P : RetainedPropagatorCorollaryParameters T.L) (N : ℕ)
    (cPair cAvg c₆ cS : ℝ) :
    retainedRegularSettingCutoff (S := S) (h.symm ▸ P) N cPair cAvg c₆ cS =
      retainedRegularSettingCutoff (S := T) P N cPair cAvg c₆ cS := by
  cases S
  dsimp only at h
  subst h
  rfl

/-- The cutoff of the regular setting is positive. -/
lemma regCutoff_pos {T : SeqDom} (P : RetainedPropagatorCorollaryParameters T.L) {cPair cAvg c₆ cS : ℝ}
    (hcPair : 0 < cPair) (hcAvg : 0 < cAvg) (hc₆ : 0 < c₆) (hcS : 0 < cS) :
    0 < retainedRegularSettingCutoff (S := T) P N cPair cAvg c₆ cS := by
  have hLn : 0 < T.L := T.Lpos
  have hN : 0 < N := NeZero.pos N
  have ha := P.a_sf_pos
  have hcut : 0 < P.cutoff N cAvg := by
    unfold RetainedPropagatorCorollaryParameters.cutoff retainedWalkThreshold
    positivity
  unfold retainedRegularSettingCutoff
  positivity

/-- `R ≥ 27(20 + 2R_W)L` implies `R ≥ 32L + 4`. -/
lemma sep_arith {L R RW : ℕ} (hL : 0 < L) (hsep : 27 * ((20 + 2 * RW) * L) ≤ R) : 32 * L + 4 ≤ R := by
  have h2 : 20 * L ≤ (20 + 2 * RW) * L := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- The regularity constant of `𝐁`: `max(9Ls, 27L²s) ≤ 27L²c_E` for `s ≤ c_E`, `L ≥ 1`. -/
lemma reg_const_arith {L s cE : ℝ} (hL : 1 ≤ L) (hs0 : 0 ≤ s) (hs : s ≤ cE) :
    max (L * (9 * s)) (L ^ 2 * (27 * s)) ≤ 27 * L ^ 2 * cE := by
  have hL2 : L ≤ L ^ 2 := by nlinarith
  refine max_le ?_ ?_ <;> nlinarith

/-- The admissibility constant: `L²·9s + L⁴·27s < c_cube` for `s < c_E`, `(9L² + 27L⁴)c_E ≤ c_cube`. -/
lemma adm_const_arith {L s cE cc : ℝ} (hL : 0 < L) (hs : s < cE) (h : (9 * L ^ 2 + 27 * L ^ 4) * cE ≤ cc) :
    L ^ 2 * (9 * s) + L ^ 4 * (27 * s) < cc := by
  have hK : 0 < 9 * L ^ 2 + 27 * L ^ 4 := by positivity
  calc L ^ 2 * (9 * s) + L ^ 4 * (27 * s) = (9 * L ^ 2 + 27 * L ^ 4) * s := by ring
    _ < (9 * L ^ 2 + 27 * L ^ 4) * cE := mul_lt_mul_of_pos_left hs hK
    _ ≤ cc := h

omit [NeZero N] in
lemma RegCovFieldOn.mono' {S : SeqDom} {E : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)} {α α' : ℝ}
    (h : RegCovFieldOn S E U A α) (hα : α ≤ α') : RegCovFieldOn S E U A α' :=
  ⟨fun i μ x h1 h2 h3 => (h.value i μ x h1 h2 h3).trans hα,
    fun i μ ν x h1 h2 h3 h4 h5 h6 => (h.difference i μ ν x h1 h2 h3 h4 h5 h6).trans hα⟩

omit [NeZero N] in
/-- `SmallWith` on `Q` implies `SmallWith` on a subset. -/
lemma smallWith_subset {G : GaugeGroup N} {S : SeqDom} {j : ℕ} {Q Q' : Set (Site (SequenceAverages.N0 S))}
    {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ} (hQ : Q' ⊆ Q)
    (h : RetainedUnit.SmallWith G S j Q U0 A'' α α₁) : RetainedUnit.SmallWith G S j Q' U0 A'' α α₁ := by
  obtain ⟨A, v, hv, hA, hA'', hg, hval, hdiff⟩ := h
  exact ⟨A, v, hv, hA, hA'', fun μ x hx hx' => hg μ x (hQ hx) (hQ hx'),
    fun μ x hx hx' => hval μ x (hQ hx) (hQ hx'),
    fun μ μ' ν x h1 h2 h3 h4 h5 => hdiff μ μ' ν x (hQ h1) (hQ h2) (hQ h3) (hQ h4) (hQ h5)⟩

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

omit [NeZero N] in
lemma enl_mono (q : Cube S hM hR) {m n : ℕ} (h : m ≤ n) : enl q m ⊆ enl q n := by
  intro x hx
  have hs := sM_pos (S := S) q.1
  have hx' : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((m : ℝ) + 1) * sM S q.1 := hx
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((n : ℝ) + 1) * sM S q.1
  nlinarith

omit [NeZero N] in
lemma qSmall_local {G : GaugeGroup N} {c : ℝ} {m : ℕ} {q : Cube S hM hR} {Φ Φ' : Quad S N}
    (hEq : Φ.EqOn Φ' (enl q m)) (h : Φ ∈ QSmall G c m q) : Φ' ∈ QSmall G c m q := by
  obtain ⟨α, α₁, h1, h2, h3, U0, B, hUB, hSW⟩ := h
  exact ⟨α, α₁, h1, h2, h3, U0, B, fun μ x hx hx' => ((hEq.2.1 μ x hx hx').1).symm.trans (hUB μ x hx hx'), hSW⟩

omit [NeZero N] in
lemma qSmall_local' {G : GaugeGroup N} {c : ℝ} {m : ℕ} {q : Cube S hM hR} {Φ Φ' : Quad S N}
    (hEq : Φ.EqOn Φ' (enl q m)) (h : Φ' ∈ QSmall G c m q) : Φ ∈ QSmall G c m q := by
  obtain ⟨α, α₁, h1, h2, h3, U0, B, hUB, hSW⟩ := h
  exact ⟨α, α₁, h1, h2, h3, U0, B, fun μ x hx hx' => ((hEq.2.1 μ x hx hx').1).trans (hUB μ x hx hx'), hSW⟩

omit [NeZero N] in
lemma qSmall_mono_c {G : GaugeGroup N} {c c' : ℝ} (hc : c ≤ c') {m : ℕ} {q : Cube S hM hR} {Φ : Quad S N}
    (h : Φ ∈ QSmall G c m q) : Φ ∈ QSmall G c' m q := by
  obtain ⟨α, α₁, h1, h2, h3, rest⟩ := h
  exact ⟨α, α₁, h1, h2, lt_of_lt_of_le h3 hc, rest⟩

omit [NeZero N] in
/-- **`𝔔_Y` is a family of local domains** (`lem:block-extension`, l. 10271), for `c_E ≤ 1/256` and `c_E ≤ c_cube`. -/
theorem qY_localDomains {G : GaugeGroup N} (hG : G.LieInput) {ccube cE : ℝ} (hcE : cE ≤ 1 / 256)
    (hcEc : cE ≤ ccube) (RX : ℕ) : IsLocalDomains G (QY (hM := hM) (hR := hR) G ccube cE RX) := by
  refine ⟨fun q r Φ Φ' hEq => ?_, fun q r U v hv hmem => ?_⟩
  · unfold QY
    split_ifs with h0 h1
    · subst h0
      exact ⟨fun h => ⟨qSmall_local hEq h.1, qSmall_local hEq h.2⟩,
        fun h => ⟨qSmall_local' hEq h.1, qSmall_local' hEq h.2⟩⟩
    · subst h1
      exact ⟨fun h => qSmall_local hEq h, fun h => qSmall_local' hEq h⟩
    · exact Iff.rfl
  · unfold QY at hmem ⊢
    split_ifs with h0 h1
    · rw [if_pos h0] at hmem
      exact (qSmall_open hG hcE 9 q U hv hmem.2).mono fun v' h hv' => ⟨qSmall_mono_c hcEc (h hv'), h hv'⟩
    · rw [if_neg h0, if_pos h1] at hmem
      exact qSmall_open hG hcE (RX + 9) q U hv hmem
    · exact Eventually.of_forall fun _ _ => Set.mem_univ _

/-- **`lem:block-extension`** (core l. 10260): `BlockExtensionStatement`. -/
theorem block_extension {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) : BlockExtensionStatement G hG := by
  intro R₀ hL28 β hβ hβ1 ccube hccube aw haw
  -- the chart of `prop:divergence-operators` at `L = R₀.L`
  obtain ⟨a, ha, hDiv⟩ :=
    retained_landau_divergence_with_global_constants_positive_uniform hG hGc hconn (L := R₀.L) R₀.three_le_L
  have hChart0 := retained_divergence_operator_uniform_chart G hGc hG hconn R₀.L R₀.L_odd R₀.three_le_L
    (cAvg := 1) one_pos ha 1 (retainedVectorSchauderGaugeCutoff N)
  obtain ⟨P₀, cPair, θ, ϱ, CQ, κ, γb, CT, CP, CR, hcPair, hθ, hr, hθr, hCQ, hκ, hγb, hCT, hcoef, hOps⟩ :=
    retained_divergence_operators_with_chart hG hGc hconn R₀ le_rfl hChart0 hDiv
  obtain ⟨cDiv, Bd, hcDiv, -, -, hOpsβ⟩ := hOps β hβ hβ1
  -- `e₀`: `L^{e₀}` above the thresholds of the reblocked sequence
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (show 1 < R₀.L by omega)
  have hLR : (0 : ℝ) < R₀.L := by linarith
  obtain ⟨e₀, hX⟩ := pow_unbounded_of_one_lt (max ((P₀.size.R_sf : ℝ) * (R₀.L : ℝ) ^ P₀.size.m_sf)
    (max ϱ (max (4 * (R₀.L : ℝ) ^ 2) (R₀.toContSeq.r1 (1 / 2) (θ / 2))))) hL1
  have hE₀ : ∀ e, e₀ ≤ e → max ((P₀.size.R_sf : ℝ) * (R₀.L : ℝ) ^ P₀.size.m_sf)
      (max ϱ (max (4 * (R₀.L : ℝ) ^ 2) (R₀.toContSeq.r1 (1 / 2) (θ / 2)))) ≤ (R₀.L : ℝ) ^ e :=
    fun e he => hX.le.trans (pow_le_pow_right₀ hL1.le he)
  -- `c_E`
  have hcutR := regCutoff_pos (T := R₀) P₀ (N := N) hcPair one_pos one_pos (schauderGaugeCutoff_pos (N := N))
  have hK1 : (0 : ℝ) < 9 * (R₀.L : ℝ) ^ 2 + 27 * (R₀.L : ℝ) ^ 4 := by positivity
  have hK2 : (0 : ℝ) < 27 * (R₀.L : ℝ) ^ 2 := by positivity
  obtain ⟨cE, hcE⟩ : ∃ cE : ℝ, cE = min (1 / 256) (min ccube (min (ccube / (9 * (R₀.L : ℝ) ^ 2 + 27 * (R₀.L : ℝ) ^ 4))
      (min (aw / (27 * (R₀.L : ℝ) ^ 2))
        (retainedRegularSettingCutoff (S := R₀) P₀ N cPair 1 1 (retainedVectorSchauderGaugeCutoff N) /
          (27 * (R₀.L : ℝ) ^ 2))))) := ⟨_, rfl⟩
  have hcE0 : 0 < cE := by
    rw [hcE]
    exact lt_min (by norm_num) (lt_min hccube (lt_min (div_pos hccube hK1) (lt_min (div_pos haw hK2)
      (div_pos hcutR hK2))))
  have hcE256 : cE ≤ 1 / 256 := by rw [hcE]; exact min_le_left _ _
  have hcEc : cE ≤ ccube := by rw [hcE]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcEa : cE ≤ ccube / (9 * (R₀.L : ℝ) ^ 2 + 27 * (R₀.L : ℝ) ^ 4) := by
    rw [hcE]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcEw : cE ≤ aw / (27 * (R₀.L : ℝ) ^ 2) := by
    rw [hcE]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcEr : cE ≤ retainedRegularSettingCutoff (S := R₀) P₀ N cPair 1 1 (retainedVectorSchauderGaugeCutoff N) /
      (27 * (R₀.L : ℝ) ^ 2) := by
    rw [hcE]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hα₁w : 27 * (R₀.L : ℝ) ^ 2 * cE ≤ aw := by
    have := mul_le_mul_of_nonneg_left hcEw hK2.le
    rwa [mul_div_cancel₀ _ hK2.ne'] at this
  have hα₁r : 27 * (R₀.L : ℝ) ^ 2 * cE ≤
      retainedRegularSettingCutoff (S := R₀) P₀ N cPair 1 1 (retainedVectorSchauderGaugeCutoff N) := by
    have := mul_le_mul_of_nonneg_left hcEr hK2.le
    rwa [mul_div_cancel₀ _ hK2.ne'] at this
  have hcEcube : (9 * (R₀.L : ℝ) ^ 2 + 27 * (R₀.L : ℝ) ^ 4) * cE ≤ ccube := by
    have := mul_le_mul_of_nonneg_left hcEa hK1.le
    rwa [mul_div_cancel₀ _ hK1.ne'] at this
  refine ⟨P₀.size.m_sf, e₀, 3, 0, cE, 27 * (R₀.L : ℝ) ^ 2, 4, P₀, a, θ, CQ, κ, γb, CT, CP, CR, hcE0,
    by linarith, hcEc, hK2.le, by norm_num, hγb, ?_⟩
  intro S hM hR e m' hme heM hWS RX RW hRX hRXW hsep ΩD hD hWide
  intro 𝔔Y 𝔔u a0c flat onBonds α₁f
  obtain ⟨hSL, h10, he, hm0, he0, hmw, -, hn, hRM21, -⟩ := hWS
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hM4 : 4 ≤ S.L ^ S.mM := by omega
  have hRK : 32 * S.L + 4 ≤ S.R := sep_arith hLpos hsep
  have hRK' : ((32 * S.L : ℕ) : ℝ) + 4 ≤ (S.R : ℝ) := by exact_mod_cast hRK
  have hm : P₀.size.m_sf ≤ S.mM := by omega
  refine ⟨⟨qY_localDomains hG hcE256 hcEc RX, fun q => ?_⟩, ?_, ?_⟩
  · -- `𝔔_Y(□, 0) ⊂ 𝔔_u(□)`
    show QY G ccube cE RX q 0 ⊆ Qu G ccube q 0
    unfold QY Qu
    rw [if_pos rfl, if_pos rfl]
    exact Set.inter_subset_left
  · -- (a)–(c)
    intro q hq Φ hadm
    have hΦ : Φ ∈ QY (hM := hM) (hR := hR) G ccube cE RX q RX := hadm q RX hq hRXW subset_rfl
    have hRX0 : RX ≠ 0 := by omega
    unfold QY at hΦ
    rw [if_neg hRX0, if_pos rfl] at hΦ
    obtain ⟨α, α₁, hα, hα₁, hlt, U0, A'', hUeq, hSW⟩ := hΦ
    have hSW' := smallWith_subset (enl_mono q (show 32 * S.L + 9 ≤ RX + 9 by omega)) hSW
    obtain ⟨v, B, hv, hBlie, hsupp, hagree, hval, hdiff⟩ := cut_extension (S := S) (j := (q.1 : ℕ))
      (c := cubeC hM hR (q := q)) (K := 32 * S.L) G hG hM4 hα hα₁ (by linarith) hSW'
    -- the scales of the support
    have hZ : ∀ x ∈ enl q (32 * S.L + 1), S.ef x ∉ S.Ω ((q.1 : ℕ) + 2) := fun x hx =>
      not_mem_Ω2_of_enl hD hq hRK' hx
    have hb : (0 : ℝ) ≤ 9 * (α + α₁) := by positivity
    have hb' : (0 : ℝ) ≤ 27 * (α + α₁) := by positivity
    have hsum : α + α₁ ≤ cE := hlt.le
    -- the regularity constant
    have hregle : max ((S.L : ℝ) * (9 * (α + α₁))) ((S.L : ℝ) ^ 2 * (27 * (α + α₁))) ≤ α₁f := by
      show _ ≤ 27 * (R₀.L : ℝ) ^ 2 * cE
      rw [hSLr]
      exact reg_const_arith hL1.le (by positivity) hsum
    have hα₁f0 : 0 ≤ α₁f := by show 0 ≤ 27 * (R₀.L : ℝ) ^ 2 * cE; positivity
    have hRegS : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) (1 : Config N (SequenceAverages.N0 S)) B α₁f :=
      RegCovFieldOn.mono' (reg_of_cut (E := nearD S (S.ef ⁻¹' ΩD)) hb hb' hZ hsupp hval hdiff) hregle
    -- the reblocked sequence
    let T := retainedBaseReblock S P₀.size.m_sf hm (retained_base_cells hm)
    have hRegT : RegCovFieldOn T (nearD T (T.ef ⁻¹' ΩD)) (1 : Config N (SequenceAverages.N0 S)) B α₁f :=
      RegCovFieldOn.mono' (reg_of_cut (S := T) (E := nearD T (T.ef ⁻¹' ΩD)) hb hb' hZ hsupp hval hdiff) hregle
    have hprod : T.R * T.L ^ T.mM = S.R * S.L ^ S.mM := by
      change S.R * S.L ^ (S.mM - P₀.size.m_sf) * S.L ^ P₀.size.m_sf = _
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
    have hLmM : (R₀.L : ℝ) ^ e ≤ (R₀.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1.le (by omega)
    have hRM1 : (R₀.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
      rw [hSL]
      push_cast
      have h1 : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
      exact le_mul_of_one_le_left (pow_pos hLR S.mM).le h1
    have hRsfN : P₀.size.R_sf * S.L ^ P₀.size.m_sf ≤ S.L ^ S.mM := by
      have h1 : (P₀.size.R_sf : ℝ) * (R₀.L : ℝ) ^ P₀.size.m_sf ≤ (R₀.L : ℝ) ^ S.mM :=
        ((le_max_left _ _).trans (hE₀ e he0)).trans hLmM
      rw [← hSLr] at h1
      exact_mod_cast h1
    have hsplit : S.L ^ S.mM = S.L ^ (S.mM - P₀.size.m_sf) * S.L ^ P₀.size.m_sf := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    have hRsfL : P₀.size.R_sf ≤ S.L ^ (S.mM - P₀.size.m_sf) :=
      Nat.le_of_mul_le_mul_right (hsplit ▸ hRsfN) (pow_pos hLpos _)
    have hRsfT : P₀.size.R_sf ≤ S.R * S.L ^ (S.mM - P₀.size.m_sf) :=
      hRsfL.trans (le_mul_of_one_le_left (Nat.zero_le _) S.one_le_R)
    have hone : (1 : Config N (SequenceAverages.N0 S)) = (RelativeAverage.oneC (N := N)).gauge (fun _ => 1) := by
      funext μ x
      show (1 : GLN) = 1 * 1 * (1 : GLN)⁻¹
      simp
    have hGeo : RetainedPairSettingGeometry (S := T) G ΩD (1 : Config N (SequenceAverages.N0 S))
        (hSL.symm ▸ P₀ : RetainedPropagatorCorollaryParameters S.L) θ ϱ := by
      refine ⟨hWide, ?_, ?_, ?_, Or.inr ⟨(param_cast hSL P₀ (fun _ Q => Q.size.m_sf)).le, fun _ => 1,
        fun _ => G.carrier.one_mem, hone⟩⟩
      · rw [param_cast hSL P₀ (fun _ Q => Q.size.R_sf)]
        exact hRsfT
      · rw [hprod, r1_eq (S := T) (T := R₀) hSL]
        have hTL : ((T.L : ℕ) : ℝ) = R₀.L := hSLr
        rw [hTL]
        exact ((le_max_right _ _).trans (hE₀ e he0)).trans (hLmM.trans hRM1)
      · show (16 : ℝ) ≤ 2 * (S.L : ℝ) ^ S.mT
        have h8 : 8 ≤ S.L ^ S.mT := by omega
        have : (8 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h8
        linarith
    have hBg := (retained_regular_pair_setting (S := T) hG hGc hconn
      (hSL.symm ▸ P₀ : RetainedPropagatorCorollaryParameters S.L) cPair 1 1 (retainedVectorSchauderGaugeCutoff N) θ ϱ
      one_pos ΩD 1 hGeo (fun _ _ => G.carrier.one_mem) 0 le_rfl (regWide_one (S := T) G _ _) B α₁f hα₁f0
      (fun μ x _ => hBlie μ x) hRegT (by
        rw [mul_zero, zero_add]
        exact (show α₁f ≤ _ from hα₁r).trans_eq (regCutoff_cast (S := T) (T := R₀) hSL P₀ _ _ _ _ _).symm)).1
    rw [mul_zero] at hBg
    have hCh := (hOpsβ T hSL ΩD 1 B 0 0 0 0 α₁f 0 0 le_rfl hcDiv.le hBg
      (Or.inr ⟨(param_cast hSL P₀ (fun _ Q => Q.size.m_sf)).le, fun _ => 1, fun _ => G.carrier.one_mem, hone⟩)
      (zero_divergence_witness hG T _ β)).1
    refine ⟨v, B, hv, hBlie, ?_, hRegS, ?_, ?_, hm, hCh⟩
    · -- (a)
      intro μ x hx hxμ
      have hx9 : x ∈ enl q (RX + 9) := enl_mono q (show 32 * S.L ≤ RX + 9 by omega) hx
      have hxμ9 : x + unit _ μ ∈ enl q (RX + 9) := enl_mono q (show 32 * S.L ≤ RX + 9 by omega) hxμ
      show AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B μ x = v x * Φ.U μ x * (v (x + unit _ μ))⁻¹
      rw [hUeq μ x hx9 hxμ9]
      exact hagree μ x hx hxμ
    · -- (b): admissibility for `𝔔_u`
      refine adm_of_cut hD RW G hBlie hZ hsupp hb hb' hval hdiff ?_
      rw [hSLr]
      exact adm_const_arith hLR hlt hcEcube
    · -- (c): `𝐔^♭` as in `thm:walks`
      refine ⟨1, 0, B, α₁f, le_rfl, fun _ _ => G.carrier.one_mem, regWide_one G _ _, fun μ x _ => hBlie μ x,
        hα₁f0, hRegS, fun μ x _ => rfl, ?_,
        fun μ x => G.complexified.mul_mem (Subgroup.subset_closure ⟨B μ x, hBlie μ x, rfl⟩) G.complexified.one_mem⟩
      rw [mul_zero, zero_add]
      exact hα₁w
  · -- (d)
    intro q K c hK hKW hc0 hcE' U0 A'' α α₁ hα hα₁ hlt hSW
    obtain ⟨v, B, hv, -, hsupp, hagree, hval, hdiff⟩ := cut_extension (S := S) (j := (q.1 : ℕ))
      (c := cubeC hM hR (q := q)) (K := K) G hG hM4 hα hα₁ (by linarith) hSW
    refine ⟨v, B, hv, hsupp, hagree, fun μ ν x => ?_⟩
    have h1 := hval μ x
    have h2 := hdiff μ ν x
    linarith

end WalkFamilies
end CoreLean

end
