module

public import CoreLean.LACubeGeom
public import CoreLean.LACubeParts
public import CoreLean.LACubeScale

@[expose] public section

/-! # A cube constituent at one scale: the terms of the four parts

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "*Second*, by
`eq:cube-near-term` with `m = λ − 1 ≥ l − 2`, each term of the sum `⁽¹⁾` is at most
`C_ctK₀²S_τη_□e^{−δ₆M/(4Lh_j)}`".

For the cube `k` of `𝒢_{m+1}` given by the data `D` of `lem:cube-terms` (`D.m = m`, `D.k = k`, `D.ζ = ζ_□`), the old
terms `𝒯` (`OD`), and a scale `j`:
* `part1_triple`: a term `(j, X, z)` of `eq:cube-constituent` which is a term of the near function: its level `λ` has
  `j ≤ λ − 1` (treated by its box) and `λ − 1 ≤ m` (`lem:term-geometry`(iv)), its box lies in `□^{∼3}`
  (`cubeTerm_near`), and `part12_term_bounds` bounds `𝖼^{Z_τ}_τ − 𝗇_τ` with the rate of `π_{λ−1}`, at least that of
  `π_{m−1}`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- The level of a term of `eq:cube-constituent` for the cube `k` of `𝒢_{m+1}`: `j + 1 + N_t ≤ λ ≤ m + 1`. -/
theorem InKCube.level {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hL : 15 ≤ S.L) {D : OldTermData S n} {m : Fin (n + 1)} {k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}}
    {τ : OldTerm S} (hτ : InKCube D m k τ) :
    τ.scale + 1 + D.Nt ≤ level S n τ.set ∧ (m : ℕ) ≤ level S n τ.set ∧ level S n τ.set ≤ (m : ℕ) + 1 ∧
      box S n τ ⊆ cube4 S m k.1 := by
  obtain ⟨hMem, hbox, -, x, hx, hzx⟩ := hτ
  obtain ⟨-, hiv⟩ := term_geometry_iv hn hR hΩ hL D hMem hbox
  obtain ⟨hlev, h4, -⟩ := hiv m k ⟨S.ef x, hx, hzx⟩
  exact ⟨hbox.1, by rcases hlev with h | h <;> omega, by rcases hlev with h | h <;> omega, h4⟩

/-- **The bound of a term of the part `⁽¹⁾`** (see the module documentation). -/
theorem part1_triple (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧ 0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj)
      {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m)
      (c₀' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjm.trans (Nat.le_of_succ_le D.hm)))
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a → 0 ≤ E₀ →
    ∀ (T : RegularTerms (S := D.S) D.Q j α₀ α₁ E₀ κ), E j = T.E →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ {X : Set (Tor (ellT D.S.L D.S.mT))} {z : Tor (ellT D.S.L D.S.mT)},
      InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ (.triple j X z) →
      OldTerm.triple j X z ∈ nearTerms (hjm.trans (Nat.le_of_succ_le D.hm)) D.m D.k →
      IsLocDomain D.S j X ∧ z ∈ X ∧ z ∈ D.S.TL j ∧ X ⊆ cube2 D.S D.m D.k ∧
      ‖termWeight βw (.triple j X z) *
          (cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H (.triple j X z) -
            nearValue D.Q D.m D.k (hjm.trans (Nat.le_of_succ_le D.hm)) c₀' (E j) D.h D.Θ D.ζ D.H
              (.triple j X z))‖ ≤
        Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize D.S j X)) *
          Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (D.m - 1) / (8 * sp D.S.L D.S.k j))) * D.η := by
  obtain ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, hB⟩ :=
    part12_term_bounds G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, fun D hβ hcD n hn hR hΩ hL OD hDm
    hgood hDζ E βw cZ j hj1 hjm c₀' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ T hET hCM' hδM hC1 hC2 X z hA hNt => ?_⟩
  classical
  have hjk : j ≤ D.S.k := hjm.trans (Nat.le_of_succ_le D.hm)
  obtain ⟨-, hp⟩ := mem_nearTerms_triple hjk D.m D.k hNt
  obtain ⟨⟨hXl, hX2⟩, hzT, hzX⟩ := (mem_nfPairs D.S hjk D.m D.k (X, z)).1 hp
  refine ⟨hXl, hzX, hzT, hX2, ?_⟩
  -- the level and the box
  obtain ⟨hlv1, hlv0, hlv2, -⟩ := InKCube.level hn hR hΩ hL hA
  set lv := level D.S n X with hlvdef
  have h1 : j + 1 + OD.Nt ≤ lv := hlv1
  have h2 : lv ≤ D.m + 1 := hlv2
  have h0 : D.m ≤ lv := hlv0
  have hjlv : j ≤ lv - 1 := by omega
  have hlvm : lv - 1 ≤ D.m := by omega
  have hZ3 : Zl D.S lv X ⊆ cube3 D.S D.m D.k :=
    (cubeTerm_near hn hR hΩ hL OD hA.1 hA.2.1 ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ hA.2.2.2 hX2 hjk).2
  have hX3 : X ⊆ cube3 D.S D.m D.k := fun w hw => by
    have := (mem_tilde_iff (S := D.S) (Nat.le_of_succ_le D.hm) D.k 2).1 (hX2 hw)
    refine (mem_tilde_iff (S := D.S) (Nat.le_of_succ_le D.hm) D.k 3).2 ?_
    have hs := stepSide_pos D.S D.m
    push_cast at this ⊢
    linarith
  -- the bounds of `part12_term_bounds`
  obtain ⟨-, h1⟩ := hB D hβ hcD hj1 hjm c₀' hXl hX3 hα₀ hα₁ hα₀a hα₁a T z ⟨hzT, hzX⟩ hCM' hδM hC1 hC2
  have hb := h1 hjlv hlvm hZ3 (cZ (.triple j X z) hA.2.2.1)
  -- the values
  have hcv : cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H (.triple j X z) =
      boxInt D.Q (Zl D.S lv X) hjk (nearTerm (cZ (.triple j X z) hA.2.2.1) T.E X z) D.h
        (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := by
    unfold cubeTermValue
    rw [dif_pos hA, hDζ]
    simp only [boxFn, hET]
    rfl
  have hnv : nearValue D.Q D.m D.k hjk c₀' (E j) D.h D.Θ D.ζ D.H (.triple j X z) =
      boxInt D.Q (cube0 D.S D.m D.k) hjk (nearTerm c₀' T.E X z) D.h
        (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := by
    simp only [nearValue, hET]
  rw [hcv, hnv, termWeight, one_mul]
  refine hb.trans ?_
  -- the rate of `π_{λ−1}` is at least that of `π_{m−1}`
  have hg : gridSide D.S (D.S.L ^ D.S.mM) (D.m - 1) ≤ gridSide D.S (D.S.L ^ D.S.mM) (lv - 1) := by
    rw [← stepSide_eq_gridSide, ← stepSide_eq_gridSide]
    have e := stepSide_add (S := D.S) (D.m - 1) (lv - 1 - (D.m - 1))
    rw [show D.m - 1 + (lv - 1 - (D.m - 1)) = lv - 1 by omega] at e
    rw [e]
    have hL1 : (1 : ℝ) ≤ (D.S.L : ℝ) ^ (lv - 1 - (D.m - 1)) := one_le_pow₀ (by exact_mod_cast D.S.Lpos)
    have hs := stepSide_pos D.S (D.m - 1)
    nlinarith
  have hspj := Lattices.sp_pos (k := D.S.k) D.S.Lpos j
  have hδ : 0 ≤ P₀.δ := P₀.δ_pos.le
  have hexp : Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (lv - 1) / (8 * sp D.S.L D.S.k j))) ≤
      Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (D.m - 1) / (8 * sp D.S.L D.S.k j))) := by
    refine Real.exp_le_exp.2 ?_
    have : gridSide D.S (D.S.L ^ D.S.mM) (D.m - 1) / (8 * sp D.S.L D.S.k j) ≤
        gridSide D.S (D.S.L ^ D.S.mM) (lv - 1) / (8 * sp D.S.L D.S.k j) :=
      div_le_div_of_nonneg_right hg (by positivity)
    nlinarith
  have hE : 0 ≤ E₀ * Real.exp (-κ * linearSize D.S j X) := by positivity
  have hη := D.hη.le
  have hK : 0 ≤ Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize D.S j X)) := by
    have : 0 ≤ C₂₀ / min α₀ α₁ := div_nonneg hC₂₀.le (le_min hα₀.le hα₁.le)
    positivity
  calc Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize D.S j X)) *
        Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (lv - 1) / (8 * sp D.S.L D.S.k j))) * D.η
      ≤ Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize D.S j X)) *
        Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (D.m - 1) / (8 * sp D.S.L D.S.k j))) * D.η :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK) hη

/-- **The bound of an action term of the part `⁽¹⁾`**: an action term `(j, z)` of `eq:cube-constituent` with
`z ∈ 𝒵_□`: its set lies in `□^{∼2}` (`pairSet_sub_cube2`), its box in `□^{∼3}` (`cubeTerm_near`), `actSet` in `□^{∼3}`
(`actSet_sub_cube3`), and `part12_action_bounds` bounds `𝖼 − 𝗇`, the weight being `−β_j`. -/
theorem part1_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a c₁₅ c₁₅' Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < c₁₅' ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧
      0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj)
      {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m)
      (c₀' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjm.trans (Nat.le_of_succ_le D.hm)))
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      3 * stepSide D.S D.m + sp D.S.L D.S.k j ≤ ellT D.S.L D.S.mT / 2 →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ {z : Site (SequenceAverages.N0 D.S)},
      InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ (.pair j z) →
      OldTerm.pair j z ∈ nearTerms (hjm.trans (Nat.le_of_succ_le D.hm)) D.m D.k →
      z ∈ cube4Sites D.S j D.m D.k ∧
      ‖termWeight βw (.pair j z) *
          (cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H (.pair j z) -
            nearValue D.Q D.m D.k (hjm.trans (Nat.le_of_succ_le D.hm)) c₀' (E j) D.h D.Θ D.ζ D.H
              (.pair j z))‖ ≤
        |βw j| * (Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅' * min α₀ α₁) ^ 2) *
          Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (D.m - 1) / (8 * sp D.S.L D.S.k j))) * D.η) := by
  obtain ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀, hB⟩ :=
    part12_action_bounds G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀,
    fun D hβ hcD n hn hR hΩ hL OD hDm hgood hDζ E βw cZ j hj1 hjm c₀' α₀ α₁ hα₀ hα₁ hα₀a hα₁a hsmall hCM' hδM
      hC1 hC2 z hA hNt => ?_⟩
  classical
  have hjk : j ≤ D.S.k := hjm.trans (Nat.le_of_succ_le D.hm)
  have hmk : D.m ≤ D.S.k := Nat.le_of_succ_le D.hm
  obtain ⟨-, hzB⟩ := mem_nearTerms_pair hjk D.m D.k hNt
  have hX2 : (OldTerm.pair (S := D.S) j z).set ⊆ cube2 D.S D.m D.k :=
    pairSet_sub_cube2 D.S hmk hj1 hjm D.k hsmall hzB
  have hlat : Blocks.InLat D.S.L j z := (Finset.mem_filter.1 hzB).2.1
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlat, ?_⟩, ?_⟩
  · have hzz : D.S.ef z ∈ (OldTerm.pair (S := D.S) j z).set := by
      show D.S.ef z ∈ cell (2 * sp D.S.L D.S.k j) (D.S.ef z)
      rw [mem_cell, sub_self, norm_zero]; have := Lattices.sp_pos (k := D.S.k) D.S.Lpos j; positivity
    have h2 := hX2 hzz
    have := (mem_tilde_iff (S := D.S) hmk D.k 2).1 h2
    refine (mem_tilde_iff (S := D.S) hmk D.k 4).2 ?_
    have hs := stepSide_pos D.S D.m
    push_cast at this ⊢
    linarith
  -- the level and the box
  obtain ⟨hlv1, hlv0, hlv2, -⟩ := InKCube.level hn hR hΩ hL hA
  set lv := level D.S n (OldTerm.pair (S := D.S) j z).set with hlvdef
  have h1 : j + 1 + OD.Nt ≤ lv := hlv1
  have h2 : lv ≤ D.m + 1 := hlv2
  have h0 : D.m ≤ lv := hlv0
  have hjlv : j ≤ lv - 1 := by omega
  have hlvm : lv - 1 ≤ D.m := by omega
  have hZ3 : Zl D.S lv (OldTerm.pair (S := D.S) j z).set ⊆ cube3 D.S D.m D.k :=
    (cubeTerm_near hn hR hΩ hL OD hA.1 hA.2.1 ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ hA.2.2.2 hX2 hjk).2
  have hact : actSet D.S j z ⊆ cube3 D.S D.m D.k := actSet_sub_cube3 D.S D.Q D.hM D.hm D.k hjm hzB
  obtain ⟨-, hb1⟩ := hB D hβ hcD hj1 hjm c₀' hlat hact hα₀ hα₁ hα₀a hα₁a hCM' hδM hC1 hC2
  have hb := hb1 hjlv hlvm hZ3 (cZ (.pair j z) hA.2.2.1)
  have hcv : cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H (.pair j z) =
      boxInt D.Q (Zl D.S lv (OldTerm.pair (S := D.S) j z).set) hjk
        (fun B => actionW (hBase D.S.L j z) (zoneE (cZ (.pair j z) hA.2.2.1) (dataL hG _ B))) D.h
        (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := by
    unfold cubeTermValue
    rw [dif_pos hA, hDζ]
    rfl
  have hnv : nearValue D.Q D.m D.k hjk c₀' (E j) D.h D.Θ D.ζ D.H (.pair j z) =
      boxInt D.Q (cube0 D.S D.m D.k) hjk (fun B => actionW (hBase D.S.L j z) (zoneE c₀' (dataL hG _ B))) D.h
        (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := rfl
  rw [hcv, hnv, termWeight, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) (abs_nonneg _)
  have hg : gridSide D.S (D.S.L ^ D.S.mM) (D.m - 1) ≤ gridSide D.S (D.S.L ^ D.S.mM) (lv - 1) := by
    rw [← stepSide_eq_gridSide, ← stepSide_eq_gridSide]
    have e := stepSide_add (S := D.S) (D.m - 1) (lv - 1 - (D.m - 1))
    rw [show D.m - 1 + (lv - 1 - (D.m - 1)) = lv - 1 by omega] at e
    rw [e]
    have hL1 : (1 : ℝ) ≤ (D.S.L : ℝ) ^ (lv - 1 - (D.m - 1)) := one_le_pow₀ (by exact_mod_cast D.S.Lpos)
    have hs := stepSide_pos D.S (D.m - 1)
    nlinarith
  have hspj := Lattices.sp_pos (k := D.S.k) D.S.Lpos j
  have hδ : 0 ≤ P₀.δ := P₀.δ_pos.le
  have hexp : Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (lv - 1) / (8 * sp D.S.L D.S.k j))) ≤
      Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (D.m - 1) / (8 * sp D.S.L D.S.k j))) := by
    refine Real.exp_le_exp.2 ?_
    have : gridSide D.S (D.S.L ^ D.S.mM) (D.m - 1) / (8 * sp D.S.L D.S.k j) ≤
        gridSide D.S (D.S.L ^ D.S.mM) (lv - 1) / (8 * sp D.S.L D.S.k j) :=
      div_le_div_of_nonneg_right hg (by positivity)
    nlinarith
  have hK : 0 ≤ Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅' * min α₀ α₁) ^ 2) := by
    have : 0 ≤ C₂₀ / min α₀ α₁ := div_nonneg hC₂₀.le (le_min hα₀.le hα₁.le)
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK) D.hη.le

/-- A term of `eq:cube-constituent` not in `𝒩(□, j)` has its set outside `□^{∼2}` and at the distance at least `Ma_m`
from the sites where `ζ_□ ≠ 0` (`cubeTerm_near`, `lem:term-geometry`(iv)). -/
theorem InKCube.far {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hL : 15 ≤ S.L) {D : OldTermData S n} {m : Fin (n + 1)} {k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}}
    {τ : OldTerm S} (hτ : InKCube D m k τ) (hjk : τ.scale ≤ S.k)
    (hN : τ ∉ nearTerms hjk m k.1) :
    ∀ p ∈ τ.set, ∀ x : Site (SequenceAverages.N0 S), zetaSite (some ⟨m, k⟩) x ≠ 0 →
      stepSide S m ≤ dist (S.ef x) p := by
  have hX2 : ¬ τ.set ⊆ cube2 S m k.1 := fun h =>
    hN (cubeTerm_near hn hR hΩ hL D hτ.1 hτ.2.1 m k hτ.2.2.2 h hjk).1
  obtain ⟨-, hiv⟩ := term_geometry_iv hn hR hΩ hL D hτ.1 hτ.2.1
  obtain ⟨x₀, hx₀, hz₀⟩ := hτ.2.2.2
  obtain ⟨-, -, -, h4⟩ := hiv m k ⟨S.ef x₀, hx₀, hz₀⟩
  intro p hp x hx
  rw [dist_comm, dist_eq_norm]
  exact h4 hX2 p hp (S.ef x) hx

/-- **The bound of a term of the part `⁽³⁾`** at the objects of the constituent (`part3_term_bound`, with the distance
from `InKCube.far`). -/
theorem part3_triple (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj)
      {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : RegularTerms (S := D.S) D.Q j α₀ α₁ E₀ κ), E j = T.E →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ {X : Set (Tor (ellT D.S.L D.S.mT))} {z : Tor (ellT D.S.L D.S.mT)},
      InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ (.triple j X z) →
      OldTerm.triple j X z ∉ nearTerms (hjm.trans (Nat.le_of_succ_le D.hm)) D.m D.k →
      IsLocDomain D.S j X ∧ z ∈ X ∧ z ∈ D.S.TL j ∧ z ∈ cube4 D.S D.m D.k ∧
      ‖termWeight βw (.triple j X z) *
          cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H (.triple j X z)‖ ≤
        Cct / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize D.S j X)) * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) *
          D.η * Real.exp (-(P₀.δ / 2) * max 0 (stepSide D.S D.m / sp D.S.L D.S.k j - 3 / 2)) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hB⟩ := part3_term_bound G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, fun D n hn hR hΩ hL OD hDm hgood hDζ E βw cZ j hj1 hjm α₀ α₁ E₀ κ hα₀ hα₁
    hα₀a hα₁a T hET hC1 hC2 X z hA hNt => ?_⟩
  classical
  have hjk : j ≤ D.S.k := hjm.trans (Nat.le_of_succ_le D.hm)
  obtain ⟨-, -, hzZ, hXl, hzX, -⟩ := hA.1
  have hzT : z ∈ D.S.TL j := (OD.Zs_sub j hzZ).1
  obtain ⟨hlv1, hlv0, hlv2, hZ4⟩ := InKCube.level hn hR hΩ hL hA
  set lv := level D.S n X with hlvdef
  have h1 : j + 1 + OD.Nt ≤ lv := hlv1
  have h2 : lv ≤ D.m + 1 := hlv2
  have hjlv : j ≤ lv - 1 := by omega
  have hlvm : lv - 1 ≤ D.m := by omega
  have hlvk : lv - 1 ≤ D.S.k := hlvm.trans (Nat.le_of_succ_le D.hm)
  have hzbox : z ∈ Zl D.S lv X :=
    Zl_far D.S hjlv hlvk hXl hzX (by rw [dist_self]; exact half_pos (stepSide_pos D.S (lv - 1)))
  refine ⟨hXl, hzX, hzT, hZ4 hzbox, ?_⟩
  have hfar := InKCube.far hn hR hΩ hL hA hjk hNt
  have hcv : cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H (.triple j X z) =
      boxInt D.Q (Zl D.S lv X) hjk (nearTerm (cZ (.triple j X z) hA.2.2.1) T.E X z) D.h
        (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := by
    unfold cubeTermValue
    rw [dif_pos hA, hDζ]
    simp only [boxFn, hET]
    rfl
  rw [hcv, termWeight, one_mul]
  exact hB D hj1 hjm hjlv hlvm hXl hZ4 (cZ (.triple j X z) hA.2.2.1) hα₀ hα₁ hα₀a hα₁a T z ⟨hzT, hzX⟩ hC1 hC2
    (fun x hx p hp => hfar p hp x (by rw [← hDζ]; exact hx))

/-- **The bound of an action term of the part `⁽³⁾`** at the objects of the constituent (`part3_action_bound` with
`d = Ma_m − 3a_j`: `X'_z` lies within `3a_j` of `z ∈ X_τ`). -/
theorem part3_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a c₁₅ Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R → D.S.Ω (n + 2) = ∅ → 15 ≤ D.S.L →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm D.S) (hj : τ.scale ≤ D.S.k), ZoneChart D.S D.Q (box D.S n τ) τ.scale hj)
      {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ {z : Site (SequenceAverages.N0 D.S)},
      InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ (.pair j z) →
      OldTerm.pair j z ∉ nearTerms (hjm.trans (Nat.le_of_succ_le D.hm)) D.m D.k →
      z ∈ cube4Sites D.S j D.m D.k ∧
      ‖termWeight βw (.pair j z) *
          cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H (.pair j z)‖ ≤
        |βw j| * (Cct / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) *
          D.η * Real.exp (-(P₀.δ / 2) * max 0 ((stepSide D.S D.m - 3 * sp D.S.L D.S.k j) / sp D.S.L D.S.k j -
            3 / 2))) := by
  obtain ⟨c₀, a, c₁₅, Cct, hc₀, ha, hc₁₅, hCct, hB⟩ := part3_action_bound G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, c₁₅, Cct, hc₀, ha, hc₁₅, hCct, fun D n hn hR hΩ hL OD hDm hgood hDζ E βw cZ j hj1 hjm α₀ α₁ hα₀
    hα₁ hα₀a hα₁a hC1 hC2 z hA hNt => ?_⟩
  classical
  have hjk : j ≤ D.S.k := hjm.trans (Nat.le_of_succ_le D.hm)
  have hlat : Blocks.InLat D.S.L j z := hA.1.2.2.1
  obtain ⟨hlv1, hlv0, hlv2, hZ4⟩ := InKCube.level hn hR hΩ hL hA
  set lv := level D.S n (OldTerm.pair (S := D.S) j z).set with hlvdef
  have h1 : j + 1 + OD.Nt ≤ lv := hlv1
  have h2 : lv ≤ D.m + 1 := hlv2
  have hjlv : j ≤ lv - 1 := by omega
  have hlvm : lv - 1 ≤ D.m := by omega
  have hlvk : lv - 1 ≤ D.S.k := hlvm.trans (Nat.le_of_succ_le D.hm)
  have hspj := Lattices.sp_pos (k := D.S.k) D.S.Lpos j
  have hzX : D.S.ef z ∈ (OldTerm.pair (S := D.S) j z).set := by
    show D.S.ef z ∈ cell (2 * sp D.S.L D.S.k j) (D.S.ef z)
    rw [mem_cell, sub_self, norm_zero]; positivity
  have hM' : 0 < 2 * D.S.L ^ (D.S.mT + (D.S.k - j)) := by have := D.S.Lpos; positivity
  have hzbox : D.S.ef z ∈ Zl D.S lv (OldTerm.pair (S := D.S) j z).set :=
    Zl_far_pt D.S hlvk hzX hspj hM' (ellT_eq D.S.Lpos hjk) (D.S.L_odd.pow (n := D.S.mM + (lv - 1 - j)))
      (stepSide_eq_pow_sp D.S hjlv) (D.S.ef_mem_TL_of hlat) (le_of_eq (dist_self _))
      (half_pos (stepSide_pos D.S (lv - 1))).le (by rw [dist_self]; exact half_pos (stepSide_pos D.S (lv - 1)))
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlat, hZ4 hzbox⟩, ?_⟩
  have hfar := InKCube.far hn hR hΩ hL hA hjk hNt
  -- the points of `X'_z` lie within `3a_j` of `z`
  have hdist : ∀ x, D.ζ x ≠ 0 → ∀ p ∈ actSet D.S j z,
      stepSide D.S D.m - 3 * sp D.S.L D.S.k j ≤ dist (D.S.ef x) p := by
    intro x hx p hp
    have h0 := hfar (D.S.ef z) hzX x (by rw [← hDζ]; exact hx)
    have hpz : dist p (D.S.ef z) ≤ 3 * sp D.S.L D.S.k j := by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => (hp μ).trans ?_
      rw [WalkFamilies.sp_eq_a0 j]
      have ha := a0_pos D.S
      have hL1 : (1 : ℝ) ≤ (D.S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast D.S.Lpos)
      nlinarith
    have := dist_triangle (D.S.ef x) p (D.S.ef z)
    linarith
  have hcv : cubeTermValue D.Q OD E ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ cZ D.h D.Θ D.H (.pair j z) =
      boxInt D.Q (Zl D.S lv (OldTerm.pair (S := D.S) j z).set) hjk
        (fun B => actionW (hBase D.S.L j z) (zoneE (cZ (.pair j z) hA.2.2.1) (dataL hG _ B))) D.h
        (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := by
    unfold cubeTermValue
    rw [dif_pos hA, hDζ]
    rfl
  rw [hcv, termWeight, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB D hj1 hjm hjlv hlvm hlat hZ4 (cZ (.pair j z) hA.2.2.1) hα₀ hα₁ hα₀a hα₁a
    hC1 hC2 _ hdist) (abs_nonneg _)

end RetainedSmallField
end CoreLean
