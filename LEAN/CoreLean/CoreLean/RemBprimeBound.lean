module

public import CoreLean.RemChartW
public import CoreLean.RemDtBound
public import CoreLean.RetainedUnitBondLocal

@[expose] public section

/-! # The bound of `B'` at the bonds of `𝖼(𝒪)` where the quadruple is small

The proof of `lem:remainder-local`: "`‖B‖_∞ ≤ (1 + 2L³C_um)r_* ≤ ½a₇` … so that `B' = B − hD̃(B)` is defined … with
`‖B'‖_∞ ≤ 2‖B‖_∞`". At a configuration `W`:

* `CB̃` is `B̃` off the central bonds and `−(Lq_{c'})⁻¹LQ̃B̃(c')` at `b₀(c')`, so on `B¹(c)` its norm is at most
  `(1 + K)‖B̃‖` if `‖(Lq_{c'})⁻¹LQ̃B̃(c')‖ ≤ K‖B̃‖` at the bonds `c'` whose central bonds lie in `B¹(c)`
  (`normC_CmapW_le`);
* `B'(b₀(c)) = B̃(b₀(c)) − (Lq_c)⁻¹LQ̃B̃(c) − (Lq_c)⁻¹D̃(CB̃)(c)`, of a norm at most `‖B̃‖ + K‖B̃‖ + K_q D`
  (`norm_BprimeW_central_le`); off the central bonds `B' = B̃` restricted to `𝖻'^*` (`norm_BprimeW_not_central_le`);
* at `Mⁿ(U)` with `U` small on sets containing the boxes of `c` and of the bonds `c'` above, `K = 2L³C_b`
  (`unit_bounds_small`), `K_q = 2L³` and `D = C_ul((1 + K)‖B̃‖)²` (`unit_Dt_small`) for `(1 + K)‖B̃‖ ≤ a₇`
  (`Bprime_central_small_bound`).
* `norm_restrictStarW_le`, `normC_CmapW_le`, `norm_BprimeW_central_le`, `norm_BprimeW_not_central_le`,
  `Bprime_central_small_bound`. -/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages LatticePaths AxialReference MultiscaleAverages RelativeAverage AverageHolo
  RegularAverages AxialStraightLattice RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Chart

variable {h m k j : ℕ} (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))

lemma norm_restrictStarW_le (B : Form1 N (nn h m k j)) (ν : Fin 4) (z : FineL h m k j) :
    ‖restrictStarW cset bset B ν z‖ ≤ ‖B‖ := by
  classical
  unfold restrictStarW
  split_ifs
  · exact (norm_le_pi_norm (B ν) z).trans (norm_le_pi_norm B ν)
  · rw [norm_zero]; exact norm_nonneg _

/-- **`‖CB̃‖_c ≤ (1 + K)‖B̃‖`** if `‖(Lq_{c'})⁻¹LQ̃B̃(c')‖ ≤ K‖B̃‖` at the bonds `c' ∈ c'` with `b₀(c') ∈ B¹(c)`. -/
lemma normC_CmapW_le [NeZero (nn h m k j)] (hj : j < k) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j))
    (y : FineL h m k j) (μ : Fin 4) {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ c' ∈ cset, BondBc y h μ (cb h m k j c').1 (cb h m k j c').2 →
      ‖qinvW W c' (((2 * h + 1 : ℕ) : ℂ) • Qt W (cm h m k j c') c'.1 h (restrictStarW cset bset B))‖ ≤ K * ‖B‖) :
    normC y h μ (CmapW cset bset W B) ≤ (1 + K) * ‖B‖ := by
  have hB := norm_nonneg B
  refine normC_le_of_bonds (by positivity) fun ν z hb => ?_
  by_cases hz : (ν, z) ∈ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))
  · obtain ⟨c', hc', e⟩ := hz
    have e1 : (cb h m k j c').1 = ν := congrArg Prod.fst e
    have e2 : (cb h m k j c').2 = z := congrArg Prod.snd e
    subst e1 e2
    have hv : CmapW cset bset W B (cb h m k j c').1 (cb h m k j c').2 =
        restrictStarW cset bset B (cb h m k j c').1 (cb h m k j c').2 -
          qinvW W c' (((2 * h + 1 : ℕ) : ℂ) • Qt W (cm h m k j c') c'.1 h (restrictStarW cset bset B)) := by
      simp only [CmapW, Pi.sub_apply, hmapW_apply_central hj cset W _ (Finset.mem_coe.1 hc')]
    rw [hv]
    have h1 := norm_restrictStarW_le cset bset B (cb h m k j c').1 (cb h m k j c').2
    have h2 := hq c' (Finset.mem_coe.1 hc') hb
    have h3 := norm_sub_le (restrictStarW cset bset B (cb h m k j c').1 (cb h m k j c').2)
      (qinvW W c' (((2 * h + 1 : ℕ) : ℂ) • Qt W (cm h m k j c') c'.1 h (restrictStarW cset bset B)))
    linarith only [h1, h2, h3]
  · have hv : CmapW cset bset W B ν z = restrictStarW cset bset B ν z := by
      simp only [CmapW, Pi.sub_apply, hmapW_apply_not_central cset W _ hz, sub_zero]
    rw [hv]
    have h1 := norm_restrictStarW_le cset bset B ν z
    have h2 : 0 ≤ K * ‖B‖ := mul_nonneg hK hB
    linarith only [h1, h2]

/-- **`‖B'(b₀(c))‖ ≤ ‖B̃‖ + K‖B̃‖ + K_qD`** at a bond `c ∈ c'` with `‖(Lq_c)⁻¹‖ ≤ K_q`,
`‖(Lq_c)⁻¹LQ̃B̃(c)‖ ≤ K‖B̃‖` and `‖D̃(CB̃)(c)‖ ≤ D`. -/
lemma norm_BprimeW_central_le (hj : j < k) (rM : ℝ) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j))
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ cset) {K Kq D : ℝ}
    (hQ : ‖qinvW W c (((2 * h + 1 : ℕ) : ℂ) • Qt W (cm h m k j c) c.1 h (restrictStarW cset bset B))‖ ≤ K * ‖B‖)
    (hq : ‖qinvW W c‖ ≤ Kq) (hD : ‖Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B)‖ ≤ D) :
    ‖BprimeW cset bset rM W B (cb h m k j c).1 (cb h m k j c).2‖ ≤ ‖B‖ + K * ‖B‖ + Kq * D := by
  rw [BprimeW_apply_central hj cset bset rM W B hc]
  have h1 := norm_restrictStarW_le cset bset B (cb h m k j c).1 (cb h m k j c).2
  have h3 := (qinvW W c).le_opNorm (Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B))
  have h4 : ‖qinvW W c‖ * ‖Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B)‖ ≤ Kq * D :=
    mul_le_mul hq hD (norm_nonneg _) ((norm_nonneg _).trans hq)
  have a1 := norm_sub_le (restrictStarW cset bset B (cb h m k j c).1 (cb h m k j c).2 -
      qinvW W c (((2 * h + 1 : ℕ) : ℂ) • Qt W (cm h m k j c) c.1 h (restrictStarW cset bset B)))
    (qinvW W c (Dt W (cm h m k j c) c.1 h (a7 h rM) (CmapW cset bset W B)))
  have a2 := norm_sub_le (restrictStarW cset bset B (cb h m k j c).1 (cb h m k j c).2)
    (qinvW W c (((2 * h + 1 : ℕ) : ℂ) • Qt W (cm h m k j c) c.1 h (restrictStarW cset bset B)))
  linarith only [h1, h3, h4, hQ, a1, a2]

/-- **Off the central bonds `‖B'(b)‖ ≤ ‖B̃‖`.** -/
lemma norm_BprimeW_not_central_le (rM : ℝ) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) {ν : Fin 4}
    {z : FineL h m k j} (hz : (ν, z) ∉ cb h m k j '' (cset : Set (Fin 4 × CoarseL h m k j))) :
    ‖BprimeW cset bset rM W B ν z‖ ≤ ‖B‖ := by
  rw [BprimeW_apply_not_central cset bset rM W B hz]
  exact norm_restrictStarW_le cset bset B ν z

end Chart

/-- **`‖B'(b₀(c))‖ ≤ (1 + K)‖B̃‖ + 2L³C_ul((1 + K)‖B̃‖)²`, `K = 2L³C_b`, at `Mⁿ(U)`**, for `U` small on sets
containing the boxes of `c` and of the bonds `c' ∈ c'` with `b₀(c') ∈ B¹(c)`, and `(1 + K)‖B̃‖ ≤ a₇`; and
`‖CB̃‖_c ≤ (1 + K)‖B̃‖`. -/
theorem Bprime_central_small_bound [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n < S.k → ∀ (U : Config N (SequenceAverages.N0 S))
        (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
        {c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n}, c₀ ∈ cset →
      (∀ c' ∈ cset, (c' = c₀ ∨ BondBc (cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
          (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
        ∃ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S))
          (B : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < c ∧
          SmallWith G S n Q U0 B α α₁ ∧
          (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) ∧
          (⋃ z ∈ DeltaP (cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ Q) →
      ∀ Bt : Form1 N (nn (hS S) S.mT S.k n),
        normC (cm (hS S) S.mT S.k n c₀) (hS S) c₀.1 (CmapW cset bset (Vq (hS S) S.mT S.k U n) Bt) ≤
          (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ ∧
        ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ ≤ a7 (hS S) rM →
        ‖BprimeW cset bset rM (Vq (hS S) S.mT S.k U n) Bt (cb (hS S) S.mT S.k n c₀).1
            (cb (hS S) S.mT S.k n c₀).2‖ ≤
          (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖) ^ 2)) := by
  have hh : 1 ≤ h := by omega
  obtain ⟨c₁, Cb, hc₁, hCb, hUB⟩ := WalkFamilies.unit_bounds_small G hGc hN h hh h28
  obtain ⟨c₂, hc₂, hUD⟩ := unit_Dt_small G hGc hN h h28 rM hrM
  refine ⟨min c₁ c₂, Cb, lt_min hc₁ hc₂, hCb, ?_⟩
  intro S hSh hlev n hn U cset bset c₀ hc₀ hloc Bt
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  set K : ℝ := 2 * Lr (hS S) ^ 3 * Cb with hKd
  have hK0 : 0 ≤ K := by positivity
  have hBt0 := norm_nonneg Bt
  -- the bounds of the unit maps at the bonds of the frame near `c₀`
  have hQb : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ‖qinvW (Vq (hS S) S.mT S.k U n) c'‖ ≤ 2 * Lr (hS S) ^ 3 ∧
      ‖qinvW (Vq (hS S) S.mT S.k U n) c' (((2 * hS S + 1 : ℕ) : ℂ) • Qt (Vq (hS S) S.mT S.k U n)
        (cm (hS S) S.mT S.k n c') c'.1 (hS S) (restrictStarW cset bset Bt))‖ ≤ K * ‖Bt‖ := by
    intro c' hc' hr
    obtain ⟨Q, U0, B, α, α₁, hα, hα₁, hαc, hSW, hU, hbox⟩ := hloc c' hc' hr
    obtain ⟨hinv, hQt, -⟩ := hUB S hSh hlev hn hα hα₁ (hαc.trans_le (min_le_left _ _)) hSW U hU
      (cm (hS S) S.mT S.k n c') c'.1 hbox
    refine ⟨hinv, ?_⟩
    have h1 := (qinvW (Vq (hS S) S.mT S.k U n) c').le_opNorm (((2 * hS S + 1 : ℕ) : ℂ) •
      Qt (Vq (hS S) S.mT S.k U n) (cm (hS S) S.mT S.k n c') c'.1 (hS S) (restrictStarW cset bset Bt))
    have h2 := hQt (restrictStarW cset bset Bt)
    have h3 := normC_le_norm (h := hS S) (cm (hS S) S.mT S.k n c') c'.1 (restrictStarW cset bset Bt)
    have h4 : ‖restrictStarW cset bset Bt‖ ≤ ‖Bt‖ :=
      (pi_norm_le_iff_of_nonneg hBt0).2 fun ν => (pi_norm_le_iff_of_nonneg hBt0).2 fun z =>
        norm_restrictStarW_le cset bset Bt ν z
    have h5 : ‖((2 * hS S + 1 : ℕ) : ℂ) • Qt (Vq (hS S) S.mT S.k U n) (cm (hS S) S.mT S.k n c') c'.1 (hS S)
        (restrictStarW cset bset Bt)‖ ≤ Cb * ‖Bt‖ :=
      h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) hCb)
    calc _ ≤ _ := h1
      _ ≤ 2 * Lr (hS S) ^ 3 * (Cb * ‖Bt‖) := mul_le_mul hinv h5 (norm_nonneg _) (by positivity)
      _ = K * ‖Bt‖ := by rw [hKd]; ring
  -- `‖CB̃‖_c ≤ (1 + K)‖B̃‖ ≤ a₇`
  have hC := normC_CmapW_le cset bset hn (Vq (hS S) S.mT S.k U n) Bt (cm (hS S) S.mT S.k n c₀) c₀.1 hK0
    fun c' hc' hb => (hQb c' hc' (Or.inr hb)).2
  refine ⟨hC, fun hBt => ?_⟩
  -- the bound of `D̃` at `c₀`
  obtain ⟨Q, U0, B, α, α₁, hα, hα₁, hαc, hSW, hU, hbox⟩ := hloc c₀ hc₀ (Or.inl rfl)
  have hD := hUD S hSh hlev hn hα hα₁ (hαc.trans_le (min_le_right _ _)) hSW U hU (cm (hS S) S.mT S.k n c₀) c₀.1
    hbox (CmapW cset bset (Vq (hS S) S.mT S.k U n) Bt) (hC.trans hBt)
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hD' : ‖Dt (Vq (hS S) S.mT S.k U n) (cm (hS S) S.mT S.k n c₀) c₀.1 (hS S) (a7 (hS S) rM)
      (CmapW cset bset (Vq (hS S) S.mT S.k U n) Bt)‖ ≤ Cul (hS S) rM * ((1 + K) * ‖Bt‖) ^ 2 :=
    hD.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hC 2) hCul)
  have hmain := norm_BprimeW_central_le cset bset hn rM (Vq (hS S) S.mT S.k U n) Bt hc₀
    (hQb c₀ hc₀ (Or.inl rfl)).2 (hQb c₀ hc₀ (Or.inl rfl)).1 hD'
  have e : ‖Bt‖ + K * ‖Bt‖ = (1 + K) * ‖Bt‖ := by ring
  linarith only [hmain, e]

end RetainedUnit
end CoreLean
