module

public import CoreLean.SS6g
public import CoreLean.P3B22c
public import CoreLean.LP3b

@[expose] public section

/-! # `prop:space-stability`(ii), SS6h: the current of `e^{ia₀𝓗_B}U₀` on `Z^{∼−2}`

Proof of (ii), "The crude bound on the disc": "For the current we use the formal current [...]
`J(e^{ia₀𝓗_τ}U₀) = J(U₀) + D^*_{U₀}D_{U₀}𝓗_τ + 𝐅(U₀, 𝓗_τ)` at the interior bonds. By `eq:current-remainder` [...]
`a_m³‖J(e^{ia₀𝓗_τ}U₀)(b)‖ ≤ L⁹(B₃ + B₆ + 1)ε₁`." For a bond `b` of `Z^{∼−2}` (the operation of `π_{m−1}`) the sites
at a distance of at most `a₀` from its ends lie in `Z^{∼−1}` (`near_tildeNeg_two`, `a₀ ≤ Ma_{m−1}/2`), so their units in
the minimal sequence of `Z` are at least `a_m` (SS6e/SS6g), the plaquettes of `U₀` with such corners are at most
`B₃ε₁(a₀/a_m)²` and `a_m³‖J(U₀)(b)‖ ≤ B₃ε₁` (SS6f), and the field `𝓗_B` of the chart satisfies `a_m‖𝓗_B‖`,
`a_m²‖∇_{U₀}𝓗_B‖`, `a_m³‖D^*D𝓗_B‖ ≤ C_mm‖B‖` there (`chart_fieldB_bounds`). The bound `moved_current_bound` with `L = 1`
(all units `≥ a_m`) gives `a_m³‖J(𝐔^Z(B))(b)‖ ≤ β + ρ + 512N(2ρ(ρ + β) + ρ³)` with `β = B₃ε₁`, `ρ = C_mm‖B‖`
(`union_critical_current`); the core's factor `L⁹` does not occur, since the units are at least `a_m` and not `L^{−3}a_m`.
* `a0_le_half_gridSide`, `union_critical_current`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `a₀ ≤ Ma_n/2`. -/
theorem a0_le_half_gridSide (S : SeqDom) (hmM : 1 ≤ S.mM) (n : ℕ) :
    a0 S ≤ gridSide S (S.L ^ S.mM) n / 2 := by
  unfold gridSide
  have h1 : (3 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    have h3 := S.three_le_L
    have : 3 ≤ S.L ^ S.mM := h3.trans (Nat.le_self_pow (by omega) S.L)
    exact_mod_cast this
  have h2 : a0 S ≤ sp S.L S.k n := by
    have := S.sp_mono (Nat.zero_le n)
    simpa [sp, a0] using this
  have h3 : 0 < a0 S := a0_pos S
  nlinarith

/-- **The current of the critical configuration of a chart on `Z^{∼−2}`.** -/
theorem union_critical_current (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ S.k) {Z : Set (Tor (ellT S.L S.mT))}
    {U V : SupportedConfig (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) N}
    (d : SupportChart hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P Q.m₁_le Z U V) {ε₁ : ℝ}
    (hOrbit : RetainedSupportedMinimalOrbitAt hG (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z)
      (supportData hG (derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) Q.P Q.m₁_le Z U) Q.P.aV0 (Q.P.B₃ * ε₁))
    (hβ0 : 0 ≤ Q.P.B₃ * ε₁) (hhs : Q.P.B₃ * ε₁ ≤ 1 / (48 * Real.sqrt N))
    (B : LBond (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) → Mat) (hB : ‖B‖ < Q.P.C_d * d.ε₁)
    (hBl : ∀ c, B c ∈ G.lieC) (hm0s : Q.P.Cmm * ‖B‖ ≤ 1 / (48 * Real.sqrt N)) :
    ∀ μ x, x ∈ bondsOf (S.ef ⁻¹' tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 2 Z) μ →
      sp S.L S.k m ^ 3 * ‖current (aC S) hG (d.criticalB B) μ x‖ ≤
        Q.P.B₃ * ε₁ + Q.P.Cmm * ‖B‖ +
          512 * N * (2 * (Q.P.Cmm * ‖B‖) * (Q.P.Cmm * ‖B‖ + Q.P.B₃ * ε₁) + (Q.P.Cmm * ‖B‖) ^ 3) := by
  intro μ x hx
  obtain ⟨hlie, hF⟩ := chart_fieldB_bounds (Q := derivedSeq S hG Q.P Q.mc m hmk Q.mc_le Z) (P := Q.P)
    (hm := Q.m₁_le) (Y := Z) d B hB hBl
  have hU0b := union_U0_bounds hGc hconn S Q hM hm1 hmk d hOrbit
  have hcrit : SupportedCriticalField (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) hG
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀ := by
    obtain ⟨-, -, -, -, hc⟩ := hOrbit
    exact hc d.U₀ d.minimal
  have hreg := hOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) d.U₀ d.minimal.1
    d.minimal.2.1 hcrit
  have hU0 : LatticeKappa.IsGField G (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) := by
    intro ρ' z
    unfold supportedConfigValue
    split_ifs
    · exact hreg.1 _
    · exact G.carrier.one_mem
  have hU0c : ∀ ρ' z, supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀ ρ' z ∈ G.complexified :=
    fun ρ' z => AverageHolo.carrier_le_complexified G hGc hconn (hU0 ρ' z)
  have hmM : 1 ≤ S.mM := by
    by_contra h0
    have h00 : S.mM = 0 := by omega
    rw [h00, pow_zero] at hM
    have : 0 < S.L ^ Q.mc := pow_pos S.Lpos _
    nlinarith
  have hsM := gridSide_pos S S.mM (m - 1)
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + (m - 1))) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := m - 1) (by have := S.mM_le; omega)
  have ha0s := a0_le_half_gridSide S hmM (m - 1)
  -- the sites near the bond lie in `Z^{∼−1}`
  have hstar : ∀ z : Site (SequenceAverages.N0 S),
      (dist (S.ef z) (S.ef x) ≤ a0 S ∨ dist (S.ef z) (S.ef (x + unit _ μ)) ≤ a0 S) →
      S.ef z ∈ tildeNeg S (gridSide S (S.L ^ S.mM) (m - 1)) 1 Z := by
    intro z hz
    rcases hz with h | h
    · exact near_tildeNeg_two S hsM hM0 hp hx.1 (h.trans ha0s)
    · exact near_tildeNeg_two S hsM hM0 hp hx.2 (h.trans ha0s)
  have hk : m ≤ (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z).k := hmk
  have hunit : ∀ z : Site (SequenceAverages.N0 S),
      (dist (S.ef z) (S.ef x) ≤ a0 S ∨ dist (S.ef z) (S.ef (x + unit _ μ)) ≤ a0 S) →
      sp S.L S.k m ≤ vectorBlockSpacing (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) z := fun z hz =>
    unit_ge_of_mem (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) hk
      (union_corner_mem S Q hM hm1 hmk (hstar z hz)).2
  have hCmm : 0 ≤ Q.P.Cmm := Q.P.B₆_nonneg.trans Q.P.B₆_le
  have hρ0 : 0 ≤ Q.P.Cmm * ‖B‖ := mul_nonneg hCmm (norm_nonneg _)
  have ha0 := a0_pos S
  have hapos := Lattices.sp_pos (k := S.k) S.Lpos m
  have haj : a0 S ≤ sp S.L S.k m := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  have hnb (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y + unit _ ν)) (S.ef y) ≤ a0 S :=
    support_neighbor_dist S y ν
  have hnb' (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y - unit _ ν)) (S.ef y) ≤ a0 S := by
    have h := support_neighbor_dist S (y - unit _ ν) ν
    rw [sub_add_cancel, dist_comm] at h
    exact h
  have hself (y : Site (SequenceAverages.N0 S)) : dist (S.ef y) (S.ef y) ≤ a0 S := by
    rw [dist_self]; exact ha0.le
  -- the bounds of the form at the sites near the bond
  have hm₀ (z : Site (SequenceAverages.N0 S))
      (hz : dist (S.ef z) (S.ef x) ≤ a0 S ∨ dist (S.ef z) (S.ef (x + unit _ μ)) ≤ a0 S) (i : Fin 4) :
      ‖d.formB B i z‖ ≤ 1 * (Q.P.Cmm * ‖B‖) / sp S.L S.k m := by
    rw [one_mul, le_div_iff₀ hapos, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hunit z hz) (norm_nonneg _)).trans (hF z i i).1
  have hm₁ (z : Site (SequenceAverages.N0 S))
      (hz : dist (S.ef z) (S.ef x) ≤ a0 S ∨ dist (S.ef z) (S.ef (x + unit _ μ)) ≤ a0 S) (i ν : Fin 4) :
      ‖Dfw (aC (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z))
        (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) ν (d.formB B i) z‖ ≤
        1 ^ 2 * (Q.P.Cmm * ‖B‖) / sp S.L S.k m ^ 2 := by
    rw [one_pow, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hapos.le (hunit z hz) 2) (norm_nonneg _)).trans
      (hF z i ν).2.1
  -- the plaquettes of `U₀` with corners near the bond
  have hplaq (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) (hνμ : ν ≠ μ)
      (hc : ∀ c : Site (SequenceAverages.N0 S), (c = y ∨ c = y + unit _ ν ∨ c = y + unit _ μ ∨
        c = y + unit _ ν + unit _ μ) →
        (dist (S.ef c) (S.ef x) ≤ a0 S ∨ dist (S.ef c) (S.ef (x + unit _ μ)) ≤ a0 S)) :
      hs (((plaq (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) ν μ y : Matˣ) : Mat) - 1) ≤
        1 ^ 2 * (Q.P.B₃ * ε₁) * (a0 S / sp S.L S.k m) ^ 2 := by
    rw [one_pow, one_mul]
    exact hU0b.1 ν μ y hνμ ⟨hstar _ (hc _ (Or.inl rfl)), hstar _ (hc _ (Or.inr (Or.inl rfl))),
      hstar _ (hc _ (Or.inr (Or.inr (Or.inl rfl)))), hstar _ (hc _ (Or.inr (Or.inr (Or.inr rfl))))⟩
  have hmem (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) (hy : y ∈ ({x, x - unit _ ν} : Finset _)) :
      y = x ∨ y = x - unit _ ν := mem_pair_finset S hy
  have hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))),
      hs (((plaq (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) ν μ y : Matˣ) : Mat) - 1) ≤
        1 ^ 2 * (Q.P.B₃ * ε₁) * (a0 S / sp S.L S.k m) ^ 2 := by
    intro ν hνμ y hy
    rcases hmem ν y hy with rfl | rfl
    · refine hplaq y ν hνμ fun c hc => ?_
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl (hself _)
      · exact Or.inl (hnb _ ν)
      · exact Or.inr (hself _)
      · exact Or.inr (star_dists S y μ ν).1
    · refine hplaq _ ν hνμ fun c hc => ?_
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl (hnb' x ν)
      · exact Or.inl (star_dists S x μ ν).2.2.1
      · exact Or.inr (star_dists S x μ ν).2.1
      · exact Or.inr (star_dists S x μ ν).2.2.2
  have hnear_y (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) (hy : y = x ∨ y = x - unit _ ν) :
      (dist (S.ef y) (S.ef x) ≤ a0 S ∨ dist (S.ef y) (S.ef (x + unit _ μ)) ≤ a0 S) ∧
      (dist (S.ef (y + unit _ ν)) (S.ef x) ≤ a0 S ∨ dist (S.ef (y + unit _ ν)) (S.ef (x + unit _ μ)) ≤ a0 S) ∧
      (dist (S.ef (y + unit _ μ)) (S.ef x) ≤ a0 S ∨ dist (S.ef (y + unit _ μ)) (S.ef (x + unit _ μ)) ≤ a0 S) := by
    rcases hy with rfl | rfl
    · exact ⟨Or.inl (hself _), Or.inl (hnb _ ν), Or.inr (hself _)⟩
    · exact ⟨Or.inl (hnb' _ ν), Or.inl (star_dists S x μ ν).2.2.1, Or.inr (star_dists S x μ ν).2.1⟩
  have hAm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))),
      ‖d.formB B ν y‖ ≤ 1 * (Q.P.Cmm * ‖B‖) / sp S.L S.k m ∧
      ‖d.formB B μ y‖ ≤ 1 * (Q.P.Cmm * ‖B‖) / sp S.L S.k m ∧
      ‖d.formB B μ (y + unit _ ν)‖ ≤ 1 * (Q.P.Cmm * ‖B‖) / sp S.L S.k m ∧
      ‖d.formB B ν (y + unit _ μ)‖ ≤ 1 * (Q.P.Cmm * ‖B‖) / sp S.L S.k m := by
    intro ν _ y hy
    obtain ⟨h0, h1, h2⟩ := hnear_y ν y (hmem ν y hy)
    exact ⟨hm₀ y h0 ν, hm₀ y h0 μ, hm₀ _ h1 μ, hm₀ _ h2 ν⟩
  have hTr : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))), ∀ W : Mat,
      ‖Ad (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀ ν y) W‖ ≤ 2 * ‖W‖ ∧
      ‖Ad (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀ μ y) W‖ ≤ 2 * ‖W‖ := by
    intro ν _ y _ W
    rw [GaugeGroup.opNorm_Ad (hU0 ν y), GaugeGroup.opNorm_Ad (hU0 μ y)]
    constructor <;> linarith [norm_nonneg W]
  have hV : ∀ ν, ν ≠ μ → ∀ W : Mat, ‖Ad ((supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
      (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀).val ⟨x, ν, false⟩) W‖ ≤
        2 * ‖W‖ := by
    intro ν _ W
    have hm : (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀).val ⟨x, ν, false⟩ ∈
          G.carrier := by
      simp only [Config.val]
      exact G.carrier.inv_mem (hU0 _ _)
    rw [GaugeGroup.opNorm_Ad hm]
    linarith [norm_nonneg W]
  have hDm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))),
      ‖Dfw (aC (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z))
        (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) ν (d.formB B μ) y‖ ≤
        1 ^ 2 * (Q.P.Cmm * ‖B‖) / sp S.L S.k m ^ 2 ∧
      ‖Dfw (aC (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z))
        (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) μ (d.formB B ν) y‖ ≤
        1 ^ 2 * (Q.P.Cmm * ‖B‖) / sp S.L S.k m ^ 2 := by
    intro ν _ y hy
    obtain ⟨h0, -, -⟩ := hnear_y ν y (hmem ν y hy)
    exact ⟨hm₁ y h0 μ ν, hm₁ y h0 ν μ⟩
  have hDν : ∀ ν, ν ≠ μ → ‖Dfw (aC (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z))
      (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) ν (d.formB B ν)
        (x - unit _ ν)‖ ≤ 1 ^ 2 * (Q.P.Cmm * ‖B‖) / sp S.L S.k m ^ 2 :=
    fun ν _ => hm₁ _ (Or.inl (hnb' x ν)) ν ν
  have hce : d.criticalB B = expMul (aC (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)) (d.formB B)
      (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) := by
    funext ρ' z
    simp only [SupportChart.criticalB, AverageHolo.moveC, expMul, Pi.smul_apply, mul_smul]
  have hcur0 := hU0b.2 μ x ⟨hstar x (Or.inl (hself x)), hstar _ (Or.inr (hself _))⟩
  have hDs : sp S.L S.k m ^ 3 * ‖Ds2 (aC (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z))
      (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀)
      (D1 (aC (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z))
        (supportedConfigValue (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z)
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc m hmk Q.mc_le Q.m₁_le Z) ⁻¹' Z) d.U₀) (d.formB B)) μ x‖ ≤
        Q.P.Cmm * ‖B‖ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hapos.le (hunit x (Or.inl (hself x))) 3) (norm_nonneg _)).trans
      (hF x μ μ).2.2
  have hL1 : (1 : ℝ) ≤ 1 := le_rfl
  have hhs' : (1 : ℝ) ^ 2 * (Q.P.B₃ * ε₁) ≤ 1 / (48 * Real.sqrt N) := by rw [one_pow, one_mul]; exact hhs
  have hm0s' : (1 : ℝ) * (Q.P.Cmm * ‖B‖) ≤ 1 / (48 * Real.sqrt N) := by rw [one_mul]; exact hm0s
  rw [hce]
  refine (moved_current_bound hG ha0 haj hL1 hρ0 hβ0 hhs' hm0s' _ hU0c (d.formB B) hlie μ x hP hAm hTr hV hDm hDν
    hcur0 hDs).trans_eq ?_
  ring

end RetainedSmallField
end CoreLean

end
